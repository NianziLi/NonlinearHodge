import NonlinearBKNMorphism.Geometry.Graphs.Coefficients
import NonlinearBKNMorphism.Geometry.Correspondence.Integral
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
# Unitary frames and the trace of the graph energy

On the real tangent spaces of the first paper we use Hermitian forms
with multiplication by i specified by the given almost complex structure.
A unitary graph frame is orthonormal for the source metric, and its
vertical identification preserves the direct sum metric. The dimension
is derived from these hypotheses and the spanning condition.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

/-- A Hermitian form relative to the specified real complex structure.
The convention is complex linearity in the second variable. -/
structure Hermitian (T : Type*) [AddCommGroup T] [Module ℝ T] (J : T →ₗ[ℝ] T) where
  form : T →ₗ[ℝ] T →ₗ[ℝ] ℂ
  linear_I : ∀ a b, form a (J b) = Complex.I * form a b
  symm : ∀ a b, form a b = star (form b a)
  pos : ∀ a, a ≠ 0 → 0 < (form a a).re

/-- The three metrics used to evaluate morphism energies. -/
structure GraphMetric (P : ComplexFiberBundleOver B V X S Y)
    (Q : ComplexFiberBundleOver B W Z S U) (I : TotalJ P) where
  source : (x : X) → Hermitian _ (I.J x)
  first : (x : X) → Hermitian _ (P.J x)
  second : (z : Z) → Hermitian _ (Q.J z)

namespace GraphChart

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  (C : GraphChart F I E n)

/-- The frame uses the metric of the graph source. The vertical pair has
the direct sum metric on both factors before taking the quotient. -/
structure IsUnitaryFor (g : GraphMetric P Q I) : Prop where
  orthonormal : ∀ x i j, (g.source x).form (C.frame x i) (C.frame x j) =
    if i = j then 1 else 0
  isometric : ∀ x a b, inner ℂ (C.identify x a) (C.identify x b) =
    (g.first x).form a.1 b.1 + (g.second (F.map x)).form a.2 b.2

def IsUnitary : Prop := ∃ g : GraphMetric P Q I, C.IsUnitaryFor g

/-- Coordinates are the Hermitian pairings with the frame. -/
def coordinates (g : GraphMetric P Q I) (x : X) : RealT B V x →ₗ[ℝ] (Fin n → ℂ) :=
  LinearMap.pi fun i => (g.source x).form (C.frame x i)

theorem coordinates_complex (g : GraphMetric P Q I) (x : X) (a : RealT B V x) :
    C.coordinates g x (I.J x a) = Complex.I • (C.coordinates g x a) := by
  funext i
  exact (g.source x).linear_I _ _

theorem coordinates_injective (g : GraphMetric P Q I) (x : X) :
    Function.Injective (C.coordinates g x) := by
  rw [← LinearMap.ker_eq_bot]
  refine bot_unique ?_
  intro a ha
  have zero (i : Fin n) : (g.source x).form (C.frame x i) a = 0 :=
    congrFun (LinearMap.mem_ker.mp ha) i
  have full : ⊤ ≤ LinearMap.ker ((g.source x).form.flip a) := by
    rw [← C.spans x]
    apply Submodule.span_le.mpr
    rintro y (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact zero i
    · change (g.source x).form (I.J x (C.frame x i)) a = 0
      rw [(g.source x).symm, (g.source x).linear_I, (g.source x).symm a,
        zero i, star_zero, mul_zero, star_zero]
  have e : (g.source x).form a a = 0 := full (Submodule.mem_top (x := a))
  rw [Submodule.mem_bot]
  by_contra ne
  have pos := (g.source x).pos a ne
  rw [e, Complex.zero_re] at pos
  exact lt_irrefl _ pos

theorem coordinates_surjective {g : GraphMetric P Q I} (h : C.IsUnitaryFor g) (x : X) :
    Function.Surjective (C.coordinates g x) := by
  intro z
  refine ⟨∑ i, ((z i).re • C.frame x i + (z i).im • I.J x (C.frame x i)), ?_⟩
  funext j
  change (g.source x).form (C.frame x j) _ = z j
  simp only [map_sum, map_add, map_smul, (g.source x).linear_I, h.orthonormal,
    Complex.real_smul]
  rw [Finset.sum_eq_single j]
  · simp [Complex.re_add_im]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

def coordinateEquiv {g : GraphMetric P Q I} (h : C.IsUnitaryFor g) (x : X) :
    RealT B V x ≃ₗ[ℝ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective (C.coordinates g x)
    ⟨C.coordinates_injective g x, C.coordinates_surjective h x⟩

/-- The source has complex dimension n, including the vertical directions. -/
theorem real_dimension (h : C.IsUnitary) (x : X) :
    Module.finrank ℝ B + Module.finrank ℝ V = 2 * n := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  obtain ⟨g,hg⟩ := h
  have he : Module.finrank ℝ (B × V) = Module.finrank ℝ (Fin n → ℂ) :=
    (C.coordinateEquiv hg x).finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ (Fin n → ℂ),
    Complex.finrank_real_complex, Module.finrank_pi, Fintype.card_fin] at he
  exact he

theorem complex_dimension (h : C.IsUnitary) (x : X) (k : ℕ)
    (hk : Module.finrank ℝ V = 2 * k) :
    Module.finrank ℂ B + k = n := by
  have he := C.real_dimension h x
  rw [hk, ← Module.finrank_mul_finrank ℝ ℂ B, Complex.finrank_real_complex,
    ← mul_add] at he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he


/-- The underlying real frame consists of the chosen vectors followed
by their rotations by the complex structure. -/
def realFrame (x : X) : Fin n ⊕ Fin n → RealT B V x :=
  Sum.elim (C.frame x) (I.J x ∘ C.frame x)

theorem realFrame_basis (h : C.IsUnitary) (x : X) : LinearIndependent ℝ (C.realFrame x) := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  have eq : Set.range (C.realFrame x) =
      Set.range (C.frame x) ∪ Set.range (I.J x ∘ C.frame x) := by
    ext y
    constructor
    · rintro ⟨(i|i),rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr i,rfl⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [eq, C.spans]
  · change Fintype.card (Fin n ⊕ Fin n) = Module.finrank ℝ (B × V)
    rw [Fintype.card_sum, Fintype.card_fin, Module.finrank_prod, C.real_dimension h x,
      two_mul]

variable (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)
  [∀ x, (C.tangent x).HasOrthogonalProjection]

/-- Orthogonal representative of the normal graph differential in a real direction. -/
def normalVelocity (x : X) (a : RealT B V x) : E x :=
  (C.tangent x)ᗮ.starProjection (C.identify x (F.graphDu H G x a))

private theorem split_energy {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (u v : D) :
    ‖u‖ ^ 2 + ‖v‖ ^ 2 = 2 * (‖(2 : ℂ)⁻¹ • (u - Complex.I • v)‖ ^ 2 +
      ‖(2 : ℂ)⁻¹ • (u + Complex.I • v)‖ ^ 2) := by
  have hp := parallelogram_law_with_norm ℂ u (Complex.I • v)
  simp only [norm_smul, Complex.norm_I, one_mul, norm_inv, Complex.norm_ofNat] at hp ⊢
  linarith only [hp]

theorem energy_in_direction (x : X) (i : Fin n) :
    ‖C.normalVelocity H G x (C.frame x i)‖ ^ 2 +
      ‖C.normalVelocity H G x (I.J x (C.frame x i))‖ ^ 2 =
      2 * ((C.coeff K θ η H G x i).normal (C.tangent x)).energy := by
  rw [split_energy]
  simp only [Components.energy, Components.normal, Components.proj, coeff, map_add, map_sub,
    map_smul, add_sub_cancel_right, sub_sub_cancel, normalVelocity]

/-- Real Gram matrix of the normal derivative. Both the ambient vertical
metric and the metric on the source enter this expression. -/
def normalGram (x : X) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun i j =>
    (inner ℂ (C.normalVelocity H G x (C.realFrame x i))
      (C.normalVelocity H G x (C.realFrame x j))).re

/-- The real trace equals twice the complex scalar energy. The multiplication
by two is the conversion between the full real frame and the complex frame. -/
theorem normal_trace (x : X) :
    LinearMap.trace ℝ _ (C.normalGram H G x).toLin' =
      2 * Frame.energy (fun y i => (C.coeff K θ η H G y i).normal (C.tangent y)) x := by
  rw [Matrix.trace_toLin'_eq, Matrix.trace, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, Frame.energy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [normalGram, Matrix.diag_apply, Matrix.of_apply, realFrame, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  exact C.energy_in_direction K θ η H G x i

end GraphChart

end

end NonlinearBKNMorphism.Graphs
