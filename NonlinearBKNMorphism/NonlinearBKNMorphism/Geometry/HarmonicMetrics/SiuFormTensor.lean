import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuLocalSign
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuExteriorSum

/-! The unbundled Siu trace form is a smooth covariant three-tensor.
The expression for the exterior derivative depends only on its germ. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Frobenius
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local instance matrixTopologyTensor : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance matrixModuleTensor : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule

private def cyclicThree (f : E → E → E → ℝ) (hc : ∀ u v w, f u v w = f v w u)
    (ha : ∀ u v w z, f (u+v) w z = f u w z + f v w z)
    (hs : ∀ (r : ℝ) u v w, f (r • u) v w = r * f u v w) :
    Three E := by
  let L (u v : E) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun w => f w u v
      map_add' := fun a b => ha a b u v
      map_smul' := fun r a => hs r a u v }
  let M (u : E) : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := L u
      map_add' := by
        intro a b
        ext w
        change f w u (a+b) = f w u a + f w u b
        rw [← hc (a+b),ha,hc a,hc b]
      map_smul' := by
        intro r a
        ext w
        change f w u (r • a) = r * f w u a
        rw [← hc (r • a),hs,hc a] }
  exact LinearMap.toContinuousLinearMap
    { toFun := M
      map_add' := by
        intro a b
        ext v w
        change f w (a+b) v = f w a v + f w b v
        rw [hc w,hc w a,hc w b,ha]
      map_smul' := by
        intro r a
        ext v w
        change f w (r • a) v = r * f w a v
        rw [hc w,hc w a,hs] }

def traceTensor (J : E →L[ℝ] E) (B : E → E →L[ℝ] HMat n) (x : E) :=
  cyclicThree (C J B x) (C_cyclic J B x) (C_add J B x) (C_smul J B x)

theorem traceTensor_apply (J : E →L[ℝ] E) (B : E → E →L[ℝ] HMat n) (x u v w : E) :
    traceTensor J B x u v w = C J B x u v w :=
  C_cyclic J B x w u v

theorem traceTensor_smooth (J : E →L[ℝ] E) {B : E → E →L[ℝ] HMat n} {x : E}
    (hB : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (traceTensor J B) x := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro u
  rw [contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_clm_apply]
  intro w
  rw [contDiffWithinAt_univ]
  simp only [traceTensor_apply]
  exact C_smooth J hB u v w

omit [FiniteDimensional ℝ E] in
theorem threeExterior_eq {J : E →L[ℝ] E} {B : E → E →L[ℝ] HMat n}
    {x : E} {c : E → Three E} (he : ∀ᶠ y in 𝓝 x, ∀ u v w, c y u v w = C J B y u v w)
    (u v w z : E) :
    threeExterior c x u v w z = dC J B x u v w z := by
  have hd (a b d : E) : fderiv ℝ (fun y => c y a b d) x = fderiv ℝ (fun y => C J B y a b d) x :=
    Filter.EventuallyEq.fderiv_eq (he.mono fun y hy => hy a b d)
  simp only [threeExterior,dC,hd]

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
