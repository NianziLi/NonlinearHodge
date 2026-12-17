import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import ComplexFiberBundle.Geometry.Energy.BeltramiKillingWedgePairing

/-!
Li–Sheng, arXiv:2602.13838v3, Joint moduli spaces of stable Higgs
bundles, proof of Proposition 6.25 near line 2761, citing CTW25,
Lemma 5.12. This is the variation calculation producing the term
(2i)⁻¹ Φν in that proof.

The reference Riemann surface carries j, acting by multiplication by i
on Tx. We use the project's adjoint atlas and its smooth (1,0)-forms.
Moving forms are real-linear in the tangent argument. Their time
derivatives are taken in fixed tangent coordinates and adjoint frames.
-/

noncomputable section

namespace NzLean.VariationNonabelianHodgeStructure.MovingHiggsTypeComponent

open Complex (I)
open Filter
open scoped Manifold ContDiff Topology
open NzLean.VariationNonabelianHodgeStructure.BeltramiKillingWedgePairing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  {E : X → Type*} [∀ x, LieRing (E x)] [∀ x, LieAlgebra ℂ (E x)]

/-- Finite-dimensional coordinates provide a norm for differentiating
in the fixed model Lie algebra without choosing a metric on ad P. -/
abbrev FibreModel (L : Type*) [LieRing L] [LieAlgebra ℂ L] :=
  Fin (Module.finrank ℂ L) → ℂ

/-- Recover the actual adjoint vector from its coordinates in frame i. -/
def fromCoords (B : AdjointAtlas X L E) (i x : X) :
    FibreModel L ≃ₗ[ℂ] E x :=
  (Module.finBasis ℂ L).equivFun.symm.trans
    (B.frame i x : E x ≃ₗ[ℂ] L).symm

/-- The model-space coordinate of a tangent vector in its preferred chart. -/
def tangentCoord (x : X) (v : Tx x) : ℂ := v

/-- Transport a coordinate vector through the inverse of chart i. -/
def chartVector (i : X) (z v : ℂ) : ℂ :=
  tangentCoord ((chartAt ℂ i).symm z) (v • realAxis i z)

/-- Evaluate a table of local coefficients in the chart centred at x. -/
def centre {W : Type*} (f : X → ℝ × ℂ → W) (t : ℝ) (x : X) : W :=
  f x (t, (chartAt ℂ x) x)

/-- Joint smoothness in the real parameter and the surface coordinates. -/
def patchSmooth (B : AdjointAtlas X L E) (U : Set ℝ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : X → ℝ × ℂ → W) : Prop :=
  ∀ (i : X) (t : ℝ), t ∈ U → ∀ z ∈ chartPart i (B.patch i),
    ContDiffAt ℝ ∞ (f i) (t, z)

/-- A smooth family of complex structures and adjoint-valued real
one-forms on a surface. The two overlap laws are the coordinate
transformation laws for endomorphisms and bundle-valued covectors.
The moving (1,0) condition is imposed separately in the theorem. -/
structure SmoothFamily (B : AdjointAtlas X L E) (U : Set ℝ) where
  j : X → ℝ × ℂ → (ℂ →L[ℝ] ℂ)
  form : X → ℝ × ℂ → (ℂ →L[ℝ] FibreModel L)
  smoothJ : patchSmooth B U j
  smoothForm : patchSmooth B U form
  square : ∀ t ∈ U, ∀ (x : X) (v : ℂ),
    centre j t x (centre j t x v) = -v
  jOverlap : ∀ (i : X) (t : ℝ), t ∈ U →
    ∀ z ∈ chartPart i (B.patch i), ∀ v : ℂ,
      centre j t ((chartAt ℂ i).symm z) (chartVector i z v) =
        chartVector i z (j i (t, z) v)
  formOverlap : ∀ (i : X) (t : ℝ), t ∈ U →
    ∀ z ∈ chartPart i (B.patch i), ∀ v : ℂ,
      let x := (chartAt ℂ i).symm z
      fromCoords B x x (centre form t x (chartVector i z v)) =
        fromCoords B i x (form i (t, z) v)

variable {B : AdjointAtlas X L E} {U : Set ℝ}

private theorem differentiable_centre
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : X → ℝ × ℂ → W} (hf : patchSmooth B U f)
    (h0 : (0 : ℝ) ∈ U) (x : X) :
    DifferentiableAt ℝ (fun t => centre f t x) 0 := by
  have hx := B.patch_subset x (B.mem_patch x)
  have hz : (chartAt ℂ x) x ∈ chartPart x (B.patch x) := by
    refine ⟨(chartAt ℂ x).map_source hx, ?_⟩
    change (chartAt ℂ x).symm ((chartAt ℂ x) x) ∈ B.patch x
    rw [(chartAt ℂ x).left_inv hx]
    exact B.mem_patch x
  have hp : ContDiffAt ℝ ∞ (fun t : ℝ => (t, (chartAt ℂ x) x)) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hc : ContDiffAt ℝ ∞ (fun t => centre f t x) (0 : ℝ) :=
    (hf x 0 h0 _ hz).comp (0 : ℝ) hp
  exact hc.differentiableAt (by simp)

/-- The time derivative of the form, evaluated on a fixed tangent vector
and returned to the actual adjoint fibre. -/
def dotPhi (F : SmoothFamily B U) (x : X) (v : Tx x) : E x :=
  fromCoords B x x
    ((deriv (fun t => centre F.form t x) 0) (tangentCoord x v))

/-- The (1,0) projector (ia + a ∘ j)/(2i). -/
def part10 (a : (x : X) → Tx x → E x) (x : X) (v : Tx x) : E x :=
  (2 * I)⁻¹ • (I • a x v + a x (I • v))

/-- The (0,1) projector (ia - a ∘ j)/(2i). -/
def part01 (a : (x : X) → Tx x → E x) (x : X) (v : Tx x) : E x :=
  (2 * I)⁻¹ • (I • a x v - a x (I • v))

theorem type_split (a : (x : X) → Tx x → E x) (x : X) (v : Tx x) :
    a x v = part10 a x v + part01 a x v := by
  have hn : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  unfold part10 part01
  rw [← smul_add, sub_eq_add_neg, add_add_add_comm, add_neg_cancel,
    add_zero, ← two_smul ℂ (I • a x v), ← mul_smul (2 : ℂ) I (a x v),
    ← mul_smul, inv_mul_cancel₀ hn, one_smul]

private theorem twiceI {W : Type*} [AddCommGroup W] [Module ℂ W] (w : W) :
    I • (I • w) = -w := by
  rw [← mul_smul, Complex.I_mul_I, neg_one_smul]

/-- The two projectors actually give the positive and negative i-types
of the time derivative with respect to the reference structure. -/
theorem dotPhi_types (F : SmoothFamily B U) (x : X) (v : Tx x) :
    part10 (dotPhi F) x (I • v) = I • part10 (dotPhi F) x v ∧
    part01 (dotPhi F) x (I • v) = (-I) • part01 (dotPhi F) x v := by
  have hneg : dotPhi F x (-v) = -dotPhi F x v := by
    have hn : tangentCoord x (-v) = -tangentCoord x v := rfl
    unfold dotPhi
    rw [hn, map_neg, map_neg]
  constructor
  · unfold part10
    rw [twiceI v, hneg, smul_comm I ((2 * I)⁻¹), smul_add I,
      twiceI (dotPhi F x v), add_comm]
  · unfold part01
    rw [twiceI v, hneg, smul_comm (-I) ((2 * I)⁻¹), neg_smul,
      smul_sub I, twiceI (dotPhi F x v), neg_sub]

/-- Differentiate A(t)(J(t)v) = i A(t)v using the product rule for
continuous linear maps. Only equality near zero is needed. -/
private theorem differentiate_type {n : ℕ}
    {A : ℝ → (ℂ →L[ℝ] (Fin n → ℂ))} {J : ℝ → (ℂ →L[ℝ] ℂ)}
    (ha : DifferentiableAt ℝ A 0) (hj : DifferentiableAt ℝ J 0) (v : ℂ)
    (ht : (fun t => I • A t v) =ᶠ[𝓝 (0 : ℝ)] (fun t => A t (J t v))) :
    I • (deriv A 0) v - (deriv A 0) (J 0 v) = A 0 ((deriv J 0) v) := by
  have hv : HasDerivAt (fun _ : ℝ => v) 0 (0 : ℝ) := hasDerivAt_const _ _
  have hjv : HasDerivAt (fun t => J t v) ((deriv J 0) v) (0 : ℝ) := by
    simpa only [map_zero, add_zero] using hj.hasDerivAt.clm_apply hv
  have hav : HasDerivAt (fun t => A t v) ((deriv A 0) v) (0 : ℝ) := by
    simpa only [map_zero, add_zero] using ha.hasDerivAt.clm_apply hv
  have hr : HasDerivAt (fun t => I • A t v) (I • (deriv A 0) v) (0 : ℝ) := by
    let K : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      I • ContinuousLinearMap.id ℝ (Fin n → ℂ)
    have hk : HasDerivAt (fun _ : ℝ => K) 0 (0 : ℝ) := hasDerivAt_const _ _
    have hd := hk.clm_apply hav
    rw [ContinuousLinearMap.zero_apply, zero_add] at hd
    exact hd
  have hl := ha.hasDerivAt.clm_apply hjv
  have he := (hl.congr_of_eventuallyEq ht).unique hr
  exact sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm _ _))

/-- Variation of a moving Higgs form. The hypotheses hj, hν and hΦ
express j₀ = j, the prescribed velocity of j, and Φ₀ = Φ.
The second equality uses ψ = part10 (dotPhi F). Both equalities are
equalities of sections evaluated on all real tangent vectors. -/
theorem movingHiggsTypeComponent [IsManifold 𝓘(ℂ, ℂ) ∞ X]
    (F : SmoothFamily B U) (Φ : Form10 B) (ν : (x : X) → Tx x → Tx x)
    (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    (hj : ∀ (x : X) (v : Tx x),
      centre F.j 0 x (tangentCoord x v) = tangentCoord x (I • v))
    (hν : ∀ (x : X) (v : Tx x),
      (deriv (fun t => centre F.j t x) 0) (tangentCoord x v) =
        tangentCoord x (ν x v))
    (hΦ : ∀ (x : X) (v : Tx x),
      fromCoords B x x (centre F.form 0 x (tangentCoord x v)) = Φ.val x v)
    (htype : ∀ t ∈ U, ∀ (x : X) (v : ℂ),
      centre F.form t x (centre F.j t x v) = I • centre F.form t x v) :
    (part01 (dotPhi F) = fun x v => (2 * I)⁻¹ • Φ.val x (ν x v)) ∧
    (dotPhi F = fun x v =>
      part10 (dotPhi F) x v + (2 * I)⁻¹ • Φ.val x (ν x v)) := by
  have h01 : ∀ (x : X) (v : Tx x),
      part01 (dotPhi F) x v = (2 * I)⁻¹ • Φ.val x (ν x v) := by
    intro x v
    have h := differentiate_type
      (differentiable_centre F.smoothForm h0 x)
      (differentiable_centre F.smoothJ h0 x) (tangentCoord x v)
      (Filter.eventually_of_mem (hU.mem_nhds h0)
        (fun t ht => (htype t ht x (tangentCoord x v)).symm))
    rw [hj x v, hν x v] at h
    have he := congrArg (fromCoords B x x) h
    rw [map_sub, map_smul, hΦ x (ν x v)] at he
    exact congrArg (fun w : E x => (2 * I)⁻¹ • w) he
  constructor
  · funext x v
    exact h01 x v
  · funext x v
    rw [← h01 x v]
    exact type_split (dotPhi F) x v

/-- In the Beltrami presentation of the parent calculation, the new
(0,1)-component is exactly the project's normalized contraction C. -/
theorem beltramiComponents [IsManifold 𝓘(ℂ, ℂ) ∞ X]
    (F : SmoothFamily B U) (Φ : Form10 B) (ν : Beltrami X)
    (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    (hj : ∀ (x : X) (v : Tx x),
      centre F.j 0 x (tangentCoord x v) = tangentCoord x (I • v))
    (hν : ∀ (x : X) (v : Tx x),
      (deriv (fun t => centre F.j t x) 0) (tangentCoord x v) =
        tangentCoord x (ν.val x v))
    (hΦ : ∀ (x : X) (v : Tx x),
      fromCoords B x x (centre F.form 0 x (tangentCoord x v)) = Φ.val x v)
    (htype : ∀ t ∈ U, ∀ (x : X) (v : ℂ),
      centre F.form t x (centre F.j t x v) = I • centre F.form t x v) :
    (part01 (dotPhi F) = fun x v => (C ν Φ).val x v) ∧
    (dotPhi F = fun x v => part10 (dotPhi F) x v + (C ν Φ).val x v) := by
  simpa only [C_apply] using
    (movingHiggsTypeComponent F Φ (fun x v => ν.val x v)
      hU h0 hj hν hΦ htype)

end NzLean.VariationNonabelianHodgeStructure.MovingHiggsTypeComponent

end
