import ComplexFiberBundle.Cohomology.TensorProducts.PulledCotangentFrame
import ComplexFiberBundle.Cohomology.Sheaves.SheafTensorContraction

/-! # Local tensor description of the coefficient sheaf in Theorem 3.5

In a holomorphic tangent frame on an open of the total space, the inverse
to tensor contraction sends a morphism `a` to the sum of the dual frame
vectors tensored with the columns of `a`. The contraction itself is
independent of this basis.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped Manifold TensorProduct

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas.PulledTangentFrame

open CoverDolbeault HolomorphicFrames

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} {k : Atlas (E := E) (B := B) f U V}
  {O : Opens X} {n : ℕ} (b : PulledTangentFrame k O n)

local notation "df" => TangentSequence.projection (E := E) (B := B) f
local notation "R" => (holomorphicScalars E O : Type _)
local notation "Ω" => k.pulledCotangent.sections O
local notation "T" => k.verticalFields.sections O
local notation "H" => k.holomorphicSequence.coefficient.sections O

local instance intrinsicTensorRowScalarAction : SMul R Ω := ⟨(k.pulledCotangentSectionModule O).smul⟩

private def rowSection (i : Fin n) : Ω :=
  ⟨fun x => (b.basis x).coord i, b.rows i⟩

private def columnSection (i : Fin n) : H →ₗ[R] T where
  toFun a := ⟨fun x => a.val x (b.basis x i),
    regular_eval k.totalFrame k.baseFrame
      (a := fun x => TangentSheaves.inclusionAt df x.val (a.val x)) a.property (b.columns i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def entry (q : Ω) (i : Fin n) : R :=
  ⟨fun x => q.val x (b.basis x i), scalarRegular_pair k.baseFrame q.property (b.columns i)⟩

private def rowEval (x : O) (w : TangentSpace 𝓘(ℂ,B) (f x.val)) : Ω →+ ℂ where
  toFun q := q.val x w
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem expandRow (q : Ω) : (∑ i, b.entry q i • b.rowSection i) = q := by
  apply Subtype.ext
  funext x
  apply (b.basis x).ext
  intro j
  change rowEval (k := k) x (b.basis x j) (∑ i, b.entry q i • b.rowSection i) = _
  rw [map_sum]
  change (∑ i, q.val x (b.basis x i) * (b.basis x).repr (b.basis x j) i) = _
  simp [Finsupp.single_apply]

/-- Recover a tensor over the holomorphic functions on O from a Hom section. -/
def inverseContraction : H →ₗ[R] k.sectionTensor O :=
  ∑ i, (TensorProduct.mk R Ω T (b.rowSection i)).comp (b.columnSection i)

private theorem inverseContraction_apply (a : H) :
    b.inverseContraction a = ∑ i, (b.rowSection i) ⊗ₜ[R] (b.columnSection i a) := by
  simp only [inverseContraction, LinearMap.sum_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply]

private def homEval (x : O) (w : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    H →+ LinearMap.ker (df x.val) where
  toFun a := a.val x w
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem contract_inverse (a : H) : k.contractTensor O (b.inverseContraction a) = a := by
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro w
  rw [b.inverseContraction_apply, map_sum]
  change homEval (k := k) x w (∑ i, k.contractTensor O (b.rowSection i ⊗ₜ[R] b.columnSection i a)) = _
  rw [map_sum]
  change (∑ i, (b.basis x).repr w i • a.val x (b.basis x i)) = _
  simp only [← map_smul, ← map_sum, Module.Basis.sum_repr]

private theorem inverse_contract_tmul (q : Ω) (v : T) :
    b.inverseContraction (k.contractTensor O (q ⊗ₜ[R] v)) = q ⊗ₜ[R] v := by
  rw [b.inverseContraction_apply]
  calc
    _ = ∑ i, ((b.entry q i) • b.rowSection i) ⊗ₜ[R] v := by
      apply Finset.sum_congr rfl
      intro i _
      exact (TensorProduct.smul_tmul («R» := R) (b.entry q i) (b.rowSection i) v).symm
    _ = _ := by rw [← TensorProduct.sum_tmul, b.expandRow]

/-- Over this framed open of X the canonical contraction of holomorphic
sections is an isomorphism over the ring of holomorphic scalar functions. -/
def contractionEquiv : k.sectionTensor O ≃ₗ[R] H :=
  LinearEquiv.ofLinear (k.contractTensor O) b.inverseContraction
    (by ext a : 1; exact b.contract_inverse a)
    (by
      apply TensorProduct.ext'
      intro q v
      exact b.inverse_contract_tmul q v)

@[simp] theorem contractionEquiv_eq (t : k.sectionTensor O) :
    b.contractionEquiv t = k.contractTensor O t := rfl

include b in
theorem bijective_contraction : Function.Bijective (k.contractTensor O) :=
  b.contractionEquiv.bijective

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas.PulledTangentFrame
