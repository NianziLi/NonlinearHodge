import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedFrames
import ComplexFiberBundle.Cohomology.TensorProducts.TensorHomCoordinates

/-! # The tensor coefficient in the Jacobian frames of an adapted atlas -/

noncomputable section

open scoped Manifold TensorProduct

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

local notation "Vert" => TangentSequence.Vertical (E := E) (B := B) f
local notation "Base" => fun x : X => TangentSpace 𝓘(ℂ, B) (f x)

/-- Restrict the true chart Jacobian to the vertical tangent. Its inverse maps
a vertical coordinate vector back to the tangent vector over the zero base direction. -/
def verticalFiberCoord (i : ι) (x : U.U i) : Vert x.val ≃ₗ[ℂ] V where
  toFun z := (k.totalD i x z.val).2
  map_add' a b := congrArg Prod.snd ((k.totalD i x).map_add a.val b.val)
  map_smul' c a := congrArg Prod.snd ((k.totalD i x).map_smul c a.val)
  invFun z := ⟨(k.totalD i x).symm (0,z), by
    apply (k.baseD i x).injective
    erw [← k.base_block i x, ContinuousLinearEquiv.apply_symm_apply, map_zero]⟩
  left_inv z := by
    apply Subtype.ext
    apply (k.totalD i x).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · erw [k.base_block, z.property, map_zero]
    · rfl
  right_inv z := congrArg Prod.snd ((k.totalD i x).apply_symm_apply (0,z))

/-- Coordinates of the coefficient tensor in precisely the Jacobians used in
the curvature and in the sheaf sequence attached to df. -/
def tensorFiberCoord (i : ι) (x : U.U i) :
    Module.Dual ℂ (Base x.val) ⊗[ℂ] Vert x.val ≃ₗ[ℂ] Module.Dual ℂ B ⊗[ℂ] V :=
  TensorHomCoordinates.change (k.baseD i x).toLinearEquiv (k.verticalFiberCoord i x)

/-- The two adapted trivializations of the same tensor agree by the
contragredient base Jacobian and the direct vertical Jacobian. -/
theorem tensorFiberCoord_overlap (i j : ι) (x : X) (hi : x ∈ U.U i) (hj : x ∈ U.U j)
    (t : Module.Dual ℂ (Base x) ⊗[ℂ] Vert x) :
    TensorHomCoordinates.change
        ((k.baseD i ⟨x, hi⟩).toLinearEquiv.symm.trans (k.baseD j ⟨x, hj⟩).toLinearEquiv)
        ((k.verticalFiberCoord i ⟨x, hi⟩).symm.trans (k.verticalFiberCoord j ⟨x, hj⟩))
        (k.tensorFiberCoord i ⟨x, hi⟩ t) = k.tensorFiberCoord j ⟨x, hj⟩ t :=
  TensorHomCoordinates.overlap _ _ _ _ _

/-- Evaluating the contracted tensor in a chart recovers exactly the scalar
component used in the local curvature calculation. -/
theorem tensorFiberCoord_component (i : ι) (x : U.U i)
    (t : Module.Dual ℂ (Base x.val) ⊗[ℂ] Vert x.val) (a : B × Module.Dual ℂ V) :
    a.2 (dualTensorHom ℂ B V (k.tensorFiberCoord i x t) a.1) =
      k.coefficientEval i x a (dualTensorHom ℂ (Base x.val) (Vert x.val) t) :=
  congrArg a.2 (TensorHomCoordinates.contract_change_apply
    (k.baseD i x).toLinearEquiv (k.verticalFiberCoord i x) t a.1)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
