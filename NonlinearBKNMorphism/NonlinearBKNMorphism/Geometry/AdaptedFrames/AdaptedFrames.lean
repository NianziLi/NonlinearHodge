import NonlinearBKNMorphism.Geometry.AtiyahClass.CurvatureRepresentative
import NonlinearBKNMorphism.Geometry.ComplexBundles.TangentForms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Adapted coordinates for tensor components in Theorem 3.5

An index consists of a coordinate base vector and a linear functional on the
vertical coordinate space. The charts enter through their actual derivatives.
We evaluate a one-form on the inverse total chart derivative before reading
these components. All component and one-form evaluations are constructed here.
-/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames

open CoverDolbeault

variable {X S E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace B S]

/-- Adapted coordinates on a chosen cover, in base–vertical order. The
Jacobian is expressed as a continuous linear equivalence at each chart
point, with a certificate that it is the derivative of the indicated chart. -/
structure Atlas (f : X → S) (U : OpenCover X ι) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] where
  chart : ι → OpenPartialHomeomorph X (B × V)
  base : ι → OpenPartialHomeomorph S B
  source : ∀ i, (chart i).source = U.U i
  inBase : ∀ i (x : U.U i), f x.val ∈ (base i).source
  adapted : ∀ i (x : U.U i), (chart i x.val).1 = base i (f x.val)
  holomorphic : ∀ x, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x
  totalD : (i : ι) → (x : U.U i) → E ≃L[ℂ] B × V
  baseD : (i : ι) → (x : U.U i) → B ≃L[ℂ] B
  total_derivative : ∀ i (x : U.U i), HasMFDerivAt 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V))
    (chart i) x.val (totalD i x).toContinuousLinearMap
  base_derivative : ∀ i (x : U.U i), HasMFDerivAt 𝓘(ℂ,B) 𝓘(ℂ,B)
    (base i) (f x.val) (baseD i x).toContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {f : X → S} {U : OpenCover X ι}

namespace Atlas

variable (k : Atlas (E := E) (B := B) f U V)
local notation "p" => TangentSequence.projection (E := E) (B := B) f
local notation "Coeff" => TangentSequence.Coefficient (E := E) (B := B) f
local notation "Omega" => TangentForms.Omega01 (E := E) (B := B) f

/-- Differentiating the defining equation of an adapted chart gives the base
block of its Jacobian. In particular the first component vanishes on ker df. -/
theorem base_block (i : ι) (x : U.U i) (v : E) :
    (k.totalD i x v).1 = k.baseD i x (p x.val v) := by
  have germ : Prod.fst ∘ (k.chart i) =ᶠ[𝓝 x.val] (k.base i) ∘ f := by
    filter_upwards [(U.U i).isOpen.mem_nhds x.property] with y hy
    exact k.adapted i ⟨y, hy⟩
  have eq := germ.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,B))
  rw [mfderiv_comp x.val (I' := 𝓘(ℂ,B).prod 𝓘(ℂ,V))
    mdifferentiableAt_fst (k.total_derivative i x).mdifferentiableAt,
    mfderiv_fst, (k.total_derivative i x).mfderiv,
    mfderiv_comp x.val (I' := 𝓘(ℂ,B)) (k.base_derivative i x).mdifferentiableAt
      (k.holomorphic x.val), (k.base_derivative i x).mfderiv] at eq
  exact congrArg (fun t : E →L[ℂ] B => t v) eq

/-- The horizontal vector with zero vertical chart component. -/
def standardSplitting (i : ι) (x : U.U i) :
    TangentSequence.HorizontalLift (E := E) (B := B) f x.val :=
  ⟨(k.totalD i x).symm.toLinearMap.comp
      ((LinearMap.inl ℂ B V).comp (k.baseD i x).toLinearMap), by
    intro v
    apply (k.baseD i x).injective
    erw [← k.base_block i x]
    exact congrArg Prod.fst ((k.totalD i x).apply_symm_apply (k.baseD i x v, 0))⟩

@[simp] theorem standard_coordinates (i : ι) (x : U.U i) (v : B) :
    k.totalD i x ((k.standardSplitting i x).val v) = (k.baseD i x v, 0) :=
  (k.totalD i x).apply_symm_apply _

/-- The scalar component of a vertical-valued homomorphism. -/
def coefficientEval (i : ι) (x : U.U i) (a : B × Module.Dual ℂ V) :
    Coeff x.val →ₗ[ℂ] ℂ where
  toFun L := a.2 ((k.totalD i x (L ((k.baseD i x).symm a.1)).val).2)
  map_add' L M := by
    let v : TangentSpace 𝓘(ℂ,B) (f x.val) := (k.baseD i x).symm a.1
    change a.2 (k.totalD i x ((L v).val + (M v).val)).2 = _
    erw [map_add, Prod.snd_add, map_add]
  map_smul' c L := by
    let v : TangentSpace 𝓘(ℂ,B) (f x.val) := (k.baseD i x).symm a.1
    change a.2 (k.totalD i x (c • (L v).val)).2 = _
    erw [map_smul]
    exact a.2.map_smul c (k.totalD i x (L v).val).2

/-- All base directions and vertical linear functionals detect the
coefficient uniquely, by separation of points by the algebraic dual. -/
theorem coefficient_ext (i : ι) (x : U.U i) {L M : Coeff x.val}
    (h : ∀ a, k.coefficientEval i x a L = k.coefficientEval i x a M) : L = M := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply (k.totalD i x).injective
  apply Prod.ext
  · erw [k.base_block, k.base_block, (L v).property, (M v).property]
  · apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    rw [map_sub]
    apply sub_eq_zero.mpr
    have eq := h (k.baseD i x v, φ)
    simp only [coefficientEval, LinearMap.coe_mk, AddHom.coe_mk] at eq
    erw [(k.baseD i x).symm_apply_apply] at eq
    exact eq

/-- The component of ∇−σ equals the vertical coordinate of the horizontal
lift ∇, because the chart splitting itself has zero vertical coordinate. -/
theorem correction_component (i : ι) (x : U.U i)
    (n : TangentSequence.HorizontalLift (E := E) (B := B) f x.val)
    (a : B × Module.Dual ℂ V) :
    k.coefficientEval i x a (Splittings.difference (k.standardSplitting i x) n) =
      a.2 ((k.totalD i x (n.val ((k.baseD i x).symm a.1))).2) := by
  change a.2 ((k.totalD i x (n.val _ - (k.standardSplitting i x).val _)).2) = _
  erw [map_sub, k.standard_coordinates]
  simp

/-- Construct the frame interfaces from tangent coordinates by evaluating
the actual conjugate-linear form on the inverse chart derivative. -/
def frames : CurvatureRepresentative.Frames U Coeff Omega B V (B × Module.Dual ℂ V) where
  chart := k.chart
  source := k.source
  component := k.coefficientEval
  form i x a u := {
    toFun := fun t => k.coefficientEval i x a (t ((k.totalD i x).symm u))
    map_add' := fun t t' => (k.coefficientEval i x a).map_add _ _
    map_smul' := fun c t => (k.coefficientEval i x a).map_smul c _ }
  separates := by
    intro i x t t' h
    apply LinearMap.ext
    intro v
    apply k.coefficient_ext
    intro a
    have eq := h a (k.totalD i x v)
    erw [(k.totalD i x).symm_apply_apply] at eq
    exact eq

end Atlas
end NonlinearHodge.PaperGeometry.AdaptedFrames
