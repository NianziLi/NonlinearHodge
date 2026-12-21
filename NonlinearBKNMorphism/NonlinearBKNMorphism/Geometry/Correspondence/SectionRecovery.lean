import NonlinearBKNMorphism.Geometry.Linearization.FlatMatrixCurvature
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoLinearization

/-!
# Recovery of the signed Higgs field

In a unitary frame split the original flat connection into its metric
and self-adjoint parts. Taking the (1,0) component of the latter
recovers the negative of the linearized field.
-/

noncomputable section
open Filter ContinuousLinearMap
open scoped Topology InnerProduct ComplexConjugate
namespace NonlinearBKNMorphism.HarmonicMetric

universe u
variable {S ι : Type*} {B E : Type u} [TopologicalSpace S]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 1000000

namespace UnitaryRecovery

def compactPart (D : EndForm B E) : EndForm B E :=
  fun v t => (2:ℂ)⁻¹ • (D v t - (D v t)†)

def symmetricPart (D : EndForm B E) : EndForm B E :=
  fun v t => (2:ℂ)⁻¹ • (D v t + (D v t)†)

def field (D : EndForm B E) : EndForm B E :=
  fun v t => (2:ℂ)⁻¹ • (symmetricPart D v t - Complex.I • symmetricPart D (Complex.I • v) t)

end UnitaryRecovery

open UnitaryRecovery

namespace AdaptedAtlas

variable (M : AdaptedAtlas S ι B E) (hm : M.LinearHarmonic)
    (i : ι) {t : B} (ht : t ∈ (M.baseChart i).target)

include hm ht in
theorem recover_chern (v : B) :
    compactPart (M.flatMatrix i) v t = (M.data i).chern v t := by
  unfold compactPart flatMatrix
  rw [map_sub, map_sub, (hm.localEquations i t ht).metric, adjoint_adjoint]
  rw [show ∀ x y z : E →L[ℂ] E, x - y - z - (-x - z - y) = x + x from
    fun _ _ _ => by abel, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

include hm ht in
theorem recover_symmetric (v : B) :
    symmetricPart (M.flatMatrix i) v t = - (M.data i).higgs v t - ((M.data i).higgs v t)† := by
  unfold symmetricPart flatMatrix
  rw [map_sub, map_sub, (hm.localEquations i t ht).metric, adjoint_adjoint]
  rw [show ∀ x y z : E →L[ℂ] E, x - y - z + (-x - z - y) = (-y-z) + (-y-z) from
    fun _ _ _ => by abel, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

include hm ht in
theorem recover_field (v : B) :
    field (M.flatMatrix i) v t = -(M.data i).higgs v t := by
  have hi : (M.data i).higgs (Complex.I • v) t = Complex.I • (M.data i).higgs v t :=
    (hm.localEquations i t ht).type10.map_smul Complex.I v
  unfold field
  rw [M.recover_symmetric hm i ht, M.recover_symmetric hm i ht, hi,
    map_smulₛₗ, Complex.conj_I, neg_smul, smul_sub Complex.I]
  simp only [smul_neg Complex.I, smul_smul Complex.I Complex.I, Complex.I_mul_I,
    neg_one_smul, neg_neg]
  rw [show ∀ x y : E →L[ℂ] E, -x-y-(x-y) = -x + -x from fun _ _ => by abel,
    ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

include hm ht in
theorem signed_equations :
    LinearHiggsAt (matrix01 (M.data i).chern) (-(M.data i).higgs) t := by
  have h := (hm.localEquations i t ht).higgs.negate
  have eq (v : B) : matrix01 (M.data i).chern v =ᶠ[𝓝 t] (-lin (part01 (M.data i).H)) v := by
    filter_upwards [(M.baseChart i).open_target.eventually_mem ht] with x hx
    exact (hm.localEquations i x hx).type01 v
  have d (v w : B) (a : E) :
      dbarEnd (matrix01 (M.data i).chern v) w t a =
        dbarEnd ((-lin (part01 (M.data i).H)) v) w t a := by
    have e := (eq v).mono (fun x hx => DFunLike.congr_fun hx a)
    unfold dbarEnd derivEnd
    rw [Filter.EventuallyEq.fderiv_eq e]
  refine ⟨?_, ?_, h.commute⟩
  · intro v w e
    rw [d,d,(eq v).eq_of_nhds,(eq w).eq_of_nhds]
    exact h.integrable v w e
  · intro v w e
    rw [(eq v).eq_of_nhds]
    exact h.holomorphic v w e

end AdaptedAtlas
end NonlinearBKNMorphism.HarmonicMetric
