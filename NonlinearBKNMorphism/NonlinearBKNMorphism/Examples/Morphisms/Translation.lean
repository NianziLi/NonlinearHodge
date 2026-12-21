import NonlinearBKNMorphism.Algebra.Hermitian.Linear
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Translation automorphisms of a product of square elliptic curves

Example 6.12, using entire lifts to the universal cover. A lift need
only respect the lattice relation. Its derivative is proved constant,
so the normalization of either integral can be checked with any
probability measure on the quotient, in particular normalized area.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Translation

open Complex MeasureTheory NonlinearBKNMorphism.Graphs

def square : PeriodPair where
  ω₁ := 1
  ω₂ := I
  indep := by rw [← Complex.coe_basisOneI]; exact Complex.basisOneI.linearIndependent

abbrev Torus := ℂ ⧸ square.lattice.toAddSubgroup

def πT : ℂ →+ Torus := QuotientAddGroup.mk' _

theorem same_point (a b : ℂ) : πT a = πT b ↔ b - a ∈ square.lattice := by
  change QuotientAddGroup.mk a = (QuotientAddGroup.mk b : Torus) ↔ _
  rw [QuotientAddGroup.eq, sub_eq_neg_add]
  rfl

/-- An entire map on the universal cover which descends to the elliptic curve. -/
structure Lift where
  f : ℂ → ℂ
  hol : Differentiable ℂ f
  respects : ∀ a b, πT a = πT b → πT (f a) = πT (f b)

namespace Lift

variable (ψ : Lift)

def map : Torus → Torus := Quotient.lift (fun z => πT (ψ.f z))
  (fun a b h => ψ.respects a b (Quotient.sound h))

@[simp] theorem map_mk (z : ℂ) : ψ.map (πT z) = πT (ψ.f z) := rfl

def translation : Torus × Torus ≃ Torus × Torus where
  toFun p := (p.1, p.2 + ψ.map p.1)
  invFun p := (p.1, p.2 - ψ.map p.1)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem translation_mk (s z : ℂ) :
    ψ.translation (πT s, πT z) = (πT s, πT (z + ψ.f s)) := by
  simp [translation]

/-- Holomorphicity of the translation on the universal cover. -/
theorem holomorphic_translation :
    Differentiable ℂ (fun p : ℂ × ℂ => (p.1, p.2 + ψ.f p.1)) :=
  differentiable_fst.prodMk (differentiable_snd.add (ψ.hol.comp differentiable_fst))

private theorem discrete_constant (g : ℂ → ℂ) (hg : Continuous g)
    (ht : ∀ z, g z ∈ square.lattice) (z w : ℂ) : g z = g w := by
  let f : ℂ → square.lattice := fun x => ⟨g x, ht x⟩
  have h : Continuous f := hg.subtype_mk ht
  exact congrArg Subtype.val ((isPreconnected_range h).subsingleton
    (Set.mem_range_self z) (Set.mem_range_self w))

theorem derivative_periodic (z w : ℂ) (hw : w ∈ square.lattice) :
    deriv ψ.f (z + w) = deriv ψ.f z := by
  have hs : ∀ x, ψ.f (x + w) - ψ.f x ∈ square.lattice := by
    intro x
    exact (same_point _ _).mp (ψ.respects _ _ ((same_point _ _).mpr (by simpa using hw)))
  have he : (fun x => ψ.f (x + w)) = fun x => ψ.f x + (ψ.f w - ψ.f 0) := by
    funext x
    have h := discrete_constant _ ((ψ.hol.continuous.comp
      (continuous_id.add continuous_const)).sub ψ.hol.continuous) hs x 0
    simpa [Function.comp_def, add_comm (ψ.f x)] using (sub_eq_iff_eq_add.mp h)
  rw [← deriv_comp_add_const ψ.f w z, he, deriv_add_const]

theorem derivative_constant (z : ℂ) : deriv ψ.f z = deriv ψ.f 0 := by
  have hd : Differentiable ℂ (deriv ψ.f) := ψ.hol.deriv
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic square.lattice _ hd.continuous
      ψ.derivative_periodic).isBounded z 0

/-- On the product flat connection the horizontal defect of the
translation is exactly the derivative of its translating function. -/
theorem horizontal_defect (s z : ℂ) :
    HasDerivAt (fun t => z + ψ.f t) (deriv ψ.f 0) s := by
  rw [← ψ.derivative_constant s]
  exact (ψ.hol s).hasDerivAt.const_add z

theorem flat_iff_constant : (∀ s z : ℂ, deriv (fun t => z + ψ.f t) s = 0) ↔
    ∀ a b, ψ.map a = ψ.map b := by
  constructor
  · intro h a b
    have hf : ∀ z, deriv ψ.f z = 0 := by
      intro z
      simpa only [zero_add] using h z 0
    induction a using QuotientAddGroup.induction_on with
    | _ a =>
      induction b using QuotientAddGroup.induction_on with
      | _ b =>
        exact congrArg πT (is_const_of_deriv_eq_zero ψ.hol hf a b)
  · intro h s z
    have ht : ∀ x, ψ.f x - ψ.f 0 ∈ square.lattice :=
      fun x => (same_point _ _).mp (h (πT 0) (πT x))
    have hc : (fun x => z + ψ.f x) = fun _ : ℂ => z + ψ.f 0 := by
      funext x
      have e := discrete_constant _ (ψ.hol.continuous.sub continuous_const) ht x 0
      exact congrArg (z + ·) (by simpa only [Pi.sub_apply, sub_self, sub_eq_zero] using e)
    rw [hc, deriv_const]


/-- A vertical vector (a,b) in the product has normal representative
(-(b-a)/2,(b-a)/2) modulo the graph of the identity. -/
def normalPart (v : ℂ × ℂ) : ℂ × ℂ :=
  normalRepresentative (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (normalProjection (LinearMap.id : ℂ →ₗ[ℂ] ℂ) v)

theorem normalPart_eq (a b : ℂ) :
    normalPart (a,b) = (-((b-a)/2), (b-a)/2) := by
  symm
  apply normalRepresentative_unique
  · simp only [normalProjection_apply, LinearMap.id_apply]
    ring
  · rw [mem_orthogonal_iff, LinearMap.adjoint_id]
    rfl

/-- Tangential component for the relative tangent line of the graph. -/
def tangentPart (v : ℂ × ℂ) : ℂ × ℂ := v - normalPart v

theorem tangentPart_eq (a b : ℂ) :
    tangentPart (a,b) = ((a+b)/2,(a+b)/2) := by
  rw [tangentPart, normalPart_eq]
  ext <;> simp <;> ring

def sumSq (v : ℂ × ℂ) := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

/-- The coefficient of u*ω_X - ω_{F,∂} on a complex tangent vector
(d,z), with d = ψ'(s)ds. The vertical component cancels. -/
theorem difference (d z : ℂ) :
    sumSq (z,z+d) - sumSq (tangentPart (z,z+d)) = ‖d‖ ^ 2 / 2 := by
  rw [tangentPart_eq, sumSq, sumSq]
  simp only [norm_div, Complex.norm_ofNat]
  have h := parallelogram_law_with_norm ℂ z (z+d)
  rw [show z - (z+d) = -d by abel, norm_neg] at h
  linarith

variable (μ : Measure Torus) [IsProbabilityMeasure μ]

/-- Area degree of ψ. Constancy of the derivative makes this independent
of the chosen lift of the point. -/
def areaDegree : ℝ :=
  ∫ s : Torus, ‖deriv ψ.f (Quotient.out s)‖ ^ 2 ∂μ

/-- Wedge u*ω_X - ω_{F,∂} with ω_Σ. The ordered horizontal and vertical
frame has coefficients 1 and λ in this evaluation. -/
def graphDegree (l : ℝ) : ℝ :=
  ∫ s : Torus, ∫ _ : Torus,
    let v := ((0 : ℂ), deriv ψ.f (Quotient.out s))
    let w := ((1 : ℂ), (1 : ℂ))
    (sumSq v - sumSq (tangentPart v)) +
      l * (sumSq w - sumSq (tangentPart w)) ∂μ ∂μ

theorem areaDegree_eq :
    ψ.areaDegree μ = ‖deriv ψ.f 0‖ ^ 2 := by
  simp only [areaDegree, ψ.derivative_constant]
  simp

theorem translation_degree (l : ℝ) : ψ.graphDegree μ l = ψ.areaDegree μ / 2 := by
  have he (d : ℂ) : sumSq (0,d) - sumSq (tangentPart (0,d)) = ‖d‖ ^ 2 / 2 := by
    simpa using difference d 0
  have hw : sumSq (1,1) - sumSq (tangentPart (1,1)) = 0 := by
    simpa using difference 0 1
  rw [ψ.areaDegree_eq μ]
  simp only [graphDegree, he, hw, ψ.derivative_constant]
  simp

theorem translation_degree_zero_iff (l : ℝ) :
    ψ.graphDegree μ l = 0 ↔ ∀ a b, ψ.map a = ψ.map b := by
  rw [translation_degree, areaDegree_eq, ← ψ.flat_iff_constant]
  simp [fun s z => (ψ.horizontal_defect s z).deriv]

/-- The identity lift gives an explicit Higgs automorphism which is
not flat, of degree 1/2 in the normalization of the example. -/
def identityLift : Lift := ⟨id, differentiable_id, fun _ _ h => h⟩

theorem example_6_12 (l : ℝ) :
    Differentiable ℂ (fun p : ℂ × ℂ => (p.1, p.2 + identityLift.f p.1)) ∧
    ¬ (∀ s z : ℂ, deriv (fun t => z + identityLift.f t) s = 0) ∧
    identityLift.graphDegree μ l = 1 / 2 := by
  refine ⟨identityLift.holomorphic_translation, ?_, ?_⟩
  · intro h
    simpa [identityLift] using h 0 0
  · rw [translation_degree, areaDegree_eq]
    simp [identityLift]

end Lift
end NonlinearBKNMorphism.GraphDegree.Translation
