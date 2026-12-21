import NonlinearBKNMorphism.Geometry.Subbundles.OperatorRegular
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveCore
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorHiggs

/-!
# Adapted unitary gauges from a smooth vector bundle

Differentiating a block-preserving transition produces another block
diagonal matrix. The ordinary connection transformation and the tensor
transformation now imply the two adapted change-of-frame laws.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace Matrix Matrix.Norms.Elementwise
open Filter Set Complex Matrix
namespace NonlinearBKNMorphism.ClassicalBundles.Vector

open Subbundles.Adapted

variable {E U Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    (e : OrthonormalBasis (U ⊕ Z) ℂ E)


open private part_blocks from NonlinearBKNMorphism.Geometry.Subbundles.GaugeTransition

namespace Atlas

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {S ι : Type*} [TopologicalSpace S] [ChartedSpace B S]
    {A : Atlas B S E ι} {i j : ι} {s : S}

def Diagonal (M : Mat U Z) : Prop := M = blocks M.toBlocks₁₁ M.toBlocks₂₂

def Aligned (A : Atlas B S E ι) (e : OrthonormalBasis (U ⊕ Z) ℂ E) : Prop :=
  ∀ i j s, s ∈ A.baseSet i ∩ A.baseSet j → Diagonal (matrixOf e (A.coordChange i j s))

private def diagProjection : Mat U Z →L[ℝ] Mat U Z :=
  (show Mat U Z →ₗ[ℝ] Mat U Z from
    { toFun := fun M => blocks M.toBlocks₁₁ M.toBlocks₂₂
      map_add' := by
        intro M N
        ext a b
        cases a <;> cases b <;> simp [blocks,toBlocks₁₁,toBlocks₂₂]
      map_smul' := by
        intro r M
        ext a b
        cases a <;> cases b <;> simp [blocks,toBlocks₁₁,toBlocks₂₂] }).toContinuousLinearMap

variable [IsManifold 𝓘(ℝ,B) ∞ S]

theorem diagonal_derivative (hd : A.Aligned e) (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j)
    (v : B) : Diagonal (matrixOf e (fderiv ℝ (A.transition i j s) (chartAt B s s) v)) := by
  let Q := (matrixOf e).restrictScalars ℝ
  let G := A.transition i j s
  let c := chartAt B s
  have hs : c.symm (c s) ∈ A.baseSet i ∩ A.baseSet j := by
    rw [c.left_inv (mem_chart_source _ _)]
    exact ⟨hi,hj⟩
  have h : Q ∘ G =ᶠ[𝓝 (c s)] (diagProjection.comp Q) ∘ G := by
    filter_upwards [(c.continuousAt_symm (c.map_source (mem_chart_source _ _))).eventually
      (((A.isOpen_baseSet i).inter (A.isOpen_baseSet j)).eventually_mem hs)] with z hz
    exact hd _ _ _ hz
  have dg : DifferentiableAt ℝ G (c s) := (A.transition_smooth hi hj).differentiableAt (by simp)
  have hh := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ Q.differentiableAt dg,Q.fderiv,
    fderiv_comp _ (diagProjection.comp Q).differentiableAt dg,(diagProjection.comp Q).fderiv] at hh
  exact DFunLike.congr_fun hh v

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem unitary_matrix (ha : A.UnitaryFrames) (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) :
    let M := matrixOf e (A.coordChange i j s)
    M * Mᴴ = 1 := by
  let r := ha.rotation i j s
  have he : r.toContinuousLinearEquiv.toContinuousLinearMap = A.coordChange i j s :=
    ContinuousLinearMap.ext fun v => ha.rotation_apply hi hj v
  exact he ▸ matrixOf_isometry e r

omit [IsManifold 𝓘(ℝ,B) ∞ S] [FiniteDimensional ℂ E] in
theorem unitary_blocks {M : Mat U Z} (hu : M * Mᴴ = 1) (hd : Diagonal M) :
    M.toBlocks₁₁ * M.toBlocks₁₁ᴴ = 1 ∧ M.toBlocks₂₂ * M.toBlocks₂₂ᴴ = 1 := by
  have h := hu
  rw [show M = _ from hd] at h
  simp only [blocks,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add] at h
  constructor
  · ext a b
    simpa only [fromBlocks_apply₁₁, Matrix.one_apply,Sum.inl.injEq] using
      congrFun (congrFun h (.inl a)) (.inl b)
  · ext a b
    simpa only [fromBlocks_apply₂₂, Matrix.one_apply,Sum.inr.injEq] using
      congrFun (congrFun h (.inr a)) (.inr b)

variable (L : A.Connection) (T : A.Higgs)

def Connection.Metric (L : A.Connection) : Prop :=
  ∀ i s, s ∈ A.baseSet i → ∀ v, IsSkew (L.form i s v)

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem connection_change (ha : A.UnitaryFrames)
    (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (v : B) :
    let M := matrixOf e (A.coordChange j i s)
    let N := matrixOf e (fderiv ℝ (A.transition j i s) (chartAt B s s) v)
    matrixOf e (L.form j s v) = Mᴴ * matrixOf e (L.form i s v) * M + Mᴴ * N := by
  have h := (L.gauge j i s hj hi v).self_of_nhds
  rw [inBase_center,inBase_center,A.transition_center] at h
  have he := congrArg (matrixOf e) h
  rw [matrixOf_comp,map_sub,matrixOf_comp] at he
  have hu := mul_eq_one_comm.mp (unitary_matrix e ha hj hi)
  dsimp only
  rw [Matrix.mul_assoc,he,Matrix.mul_sub,← Matrix.mul_assoc,hu,Matrix.one_mul,sub_add_cancel]

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem tensor_change (ha : A.UnitaryFrames)
    (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (v : B) :
    let M := matrixOf e (A.coordChange j i s)
    matrixOf e (T.form j s v) = Mᴴ * matrixOf e (T.form i s v) * M := by
  have he := congrArg (matrixOf e) (T.gauge j i s hj hi v)
  rw [matrixOf_comp,matrixOf_comp] at he
  have hu := mul_eq_one_comm.mp (unitary_matrix e ha hj hi)
  dsimp only
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,hu,Matrix.one_mul]

theorem adapted_change (ha : A.UnitaryFrames) (hd : A.Aligned e)
    (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (v : B) :
    Change (matrixPart e (L.form i s) v) (matrixPart e (T.form i s) v)
      (matrixPart e (L.form j s) v) (matrixPart e (T.form j s) v) := by
  let M := matrixOf e (A.coordChange j i s)
  obtain ⟨hg,hh⟩ := unitary_blocks (unitary_matrix e ha hj hi) (hd j i s ⟨hj,hi⟩)
  have hm : M = blocks M.toBlocks₁₁ M.toBlocks₂₂ := hd j i s ⟨hj,hi⟩
  let N := fun w => matrixOf e (fderiv ℝ (A.transition j i s) (chartAt B s s) w)
  have hn (w : B) : N w = blocks (N w).toBlocks₁₁ (N w).toBlocks₂₂ :=
    diagonal_derivative e hd hj hi w
  rw [holomorphic_matrixPart e _ (T.type10 i s hi),holomorphic_matrixPart e _ (T.type10 j s hj)]
  have ht := tensor_change e T ha hi hj v
  have hA := connection_change e L ha hi hj v
  have hB := connection_change e L ha hi hj (I • v)
  dsimp only at ht hA hB
  dsimp only [M] at hm
  dsimp only [N] at hn
  rw [hm] at ht
  rw [hm,hn v] at hA
  rw [hm,hn (I • v)] at hB
  rw [matrixPart_apply,matrixPart_apply,hA,hB,part_blocks]
  exact ⟨_,_,_,_,hg,hh,rfl,ht⟩

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]

def adaptedGauges (ha : A.UnitaryFrames) (hd : A.Aligned e) : Gauges B S U Z where
  index := ι
  patch := A.baseSet
  isOpen := A.isOpen_baseSet
  cover s := ⟨_,A.mem_baseSet_at s⟩
  A i s := matrixPart e (L.form i s)
  T i s := matrixPart e (T.form i s)
  smoothA i s hs := (regularAt_iff _ _).mpr (matrix_centered e L.form i s (L.smooth i s hs))
  smoothT i s hs := (regularAt_iff _ _).mpr (matrix_centered e T.form i s (T.smooth i s hs))
  change _ _ _ hi hj := adapted_change e L T ha hd hi hj

end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
