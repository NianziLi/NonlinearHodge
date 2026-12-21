import NonlinearBKNMorphism.Geometry.Subbundles.GaugeTransition
import NonlinearBKNMorphism.Geometry.Subbundles.GaugeCompression
import NonlinearBKNMorphism.Analysis.ChernLu.NormalLinear

/-!
# Connection and endomorphism matrices in a fixed unitary basis

We convert operators to the adapted matrix convention and recover
a skew-adjoint real connection from its complex-linear part.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace ComplexConjugate Matrix Matrix.Norms.Elementwise
open Filter Set Complex Matrix
namespace NonlinearBKNMorphism.ClassicalBundles.Vector

open Subbundles.Adapted

variable {E U Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    (e : OrthonormalBasis (U ⊕ Z) ℂ E)


def matrixOf : (E →L[ℂ] E) →L[ℂ] Mat U Z :=
  ((LinearMap.toMatrix e.toBasis e.toBasis).toLinearMap.comp
    (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap

theorem matrixOf_apply (A : E →L[ℂ] E) (a b : U ⊕ Z) :
    matrixOf e A a b = ⟪e a,A (e b)⟫_ℂ := by
  change LinearMap.toMatrix e.toBasis e.toBasis A.toLinearMap a b = _
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
  rfl

theorem action_matrixOf (A : E →L[ℂ] E) : Gauges.action e (matrixOf e A) = A := by
  ext v
  exact DFunLike.congr_fun (Matrix.toLin_toMatrix e.toBasis e.toBasis A.toLinearMap) v

theorem matrixOf_comp (A T : E →L[ℂ] E) :
    matrixOf e (A.comp T) = matrixOf e A * matrixOf e T :=
  LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis _ _

theorem matrixOf_isometry (R : E ≃ₗᵢ[ℂ] E) :
    matrixOf e R.toContinuousLinearEquiv.toContinuousLinearMap *
      (matrixOf e R.toContinuousLinearEquiv.toContinuousLinearMap)ᴴ = 1 := by
  let A := R.toContinuousLinearEquiv.toContinuousLinearMap
  let T := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have ha : matrixOf e T = (matrixOf e A)ᴴ := by
    ext i j
    rw [conjTranspose_apply,matrixOf_apply,matrixOf_apply]
    change ⟪e i,R.symm (e j)⟫_ℂ = conj ⟪e j,R (e i)⟫_ℂ
    rw [← R.inner_map_map (e i) (R.symm (e j)),R.apply_symm_apply,inner_conj_symm]
  change matrixOf e A * (matrixOf e A)ᴴ = _
  rw [← ha,← matrixOf_comp]
  have ht : A.comp T = ContinuousLinearMap.id ℂ E := by
    ext v
    exact R.apply_symm_apply v
  rw [ht]
  exact LinearMap.toMatrix_id _

def IsSkew (A : E →L[ℂ] E) : Prop :=
  ∀ u v, ⟪A u,v⟫_ℂ + ⟪u,A v⟫_ℂ = 0

theorem matrixOf_skew (A : E →L[ℂ] E) (h : IsSkew A) :
    (matrixOf e A)ᴴ = -matrixOf e A := by
  ext i j
  rw [conjTranspose_apply,Matrix.neg_apply,matrixOf_apply,matrixOf_apply]
  change conj ⟪e j,A (e i)⟫_ℂ = _
  rw [inner_conj_symm]
  exact eq_neg_of_add_eq_zero_left (h _ _)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def matrixPart (L : B →L[ℝ] E →L[ℂ] E) : Form B U Z :=
  (matrixOf e).comp (ChernLu.Normal.linearPart L)

theorem matrixPart_apply (L : B →L[ℝ] E →L[ℂ] E) (v : B) :
    matrixPart e L v = part (matrixOf e (L v)) (matrixOf e (L (I • v))) := by
  change matrixOf e ((2 : ℂ)⁻¹ • (L v - I • L (I • v))) = _
  rw [map_smul,map_sub,map_smul]
  rfl

theorem skew_matrixPart (L : B →L[ℝ] E →L[ℂ] E) (h : ∀ v, IsSkew (L v)) (v : B) :
    skew (matrixPart e L v) = matrixOf e (L v) := by
  rw [matrixPart_apply]
  exact skew_part _ _ (matrixOf_skew e _ (h v)) (matrixOf_skew e _ (h _))

theorem holomorphic_matrixPart (L : B →L[ℝ] E →L[ℂ] E)
    (h : ∀ v, L (I • v) = I • L v) (v : B) : matrixPart e L v = matrixOf e (L v) := by
  rw [matrixPart_apply,h,map_smul,part,smul_smul,I_mul_I,neg_one_smul]
  module

end NonlinearBKNMorphism.ClassicalBundles.Vector
