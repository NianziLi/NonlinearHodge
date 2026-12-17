import ComplexFiberBundle.Geometry.HodgeVariation.LocalizedTangentDirections

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000


namespace DiskMotion
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

def move (l : B →L[ℂ] ℂ) (p : ℂ → ℂ) (q : B × ℂ) :=
  (q.1,q.2 + l q.1 * p q.2)

def shear (l : B →L[ℂ] ℂ) (v : ℂ) : (B × ℂ) ≃L[ℝ] (B × ℂ) where
  toFun q := (q.1,q.2 + l q.1 * v)
  invFun q := (q.1,q.2 - l q.1 * v)
  left_inv := by intro q; simp
  right_inv := by intro q; simp
  map_add' := by
    intro q t
    apply Prod.ext
    · rfl
    simp only [Prod.snd_add,Prod.fst_add,map_add]
    ring
  map_smul' := by
    intro c q
    apply Prod.ext
    · rfl
    simp [smul_add,mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (l : B →L[ℂ] ℂ) {p : ℂ → ℂ} {z : ℂ}

theorem smooth (h : ContDiffAt ℝ ∞ p z) (b : B) : ContDiffAt ℝ ∞ (move l p) (b,z) :=
  contDiffAt_fst.prodMk (contDiffAt_snd.add
    (((l.restrictScalars ℝ).contDiff.contDiffAt.comp _ contDiffAt_fst).mul
      (h.comp _ contDiffAt_snd)))

theorem analytic (h : AnalyticAt ℂ p z) (b : B) : AnalyticAt ℂ (move l p) (b,z) :=
  analyticAt_fst.prod (analyticAt_snd.add
    (((l.analyticAt b).comp analyticAt_fst).mul (h.comp analyticAt_snd)))

theorem central_derivative (h : ContDiffAt ℝ ∞ p z) :
    HasFDerivAt (move l p) (shear l (p z) : B × ℂ →L[ℝ] B × ℂ) (0,z) := by
  let a := ContinuousLinearMap.fst ℝ B ℂ
  let c := ContinuousLinearMap.snd ℝ B ℂ
  have hl := (l.restrictScalars ℝ).hasFDerivAt.comp (0,z) a.hasFDerivAt
  have hp := (h.differentiableAt (by simp)).hasFDerivAt.comp ((0:B),z) c.hasFDerivAt
  have ht := a.hasFDerivAt.prodMk (c.hasFDerivAt.add (hl.mul hp))
  convert! ht using 1
  ext q <;> simp [a,c,shear,mul_comm]

variable [CompleteSpace B]

theorem near_center (h : ContDiffAt ℝ ∞ p z) :
    ∀ᶠ q in 𝓝 ((0:B),z), IsUnit (fderiv ℝ (move l p) q) := by
  have hc := (smooth l h 0).continuousAt_fderiv (by simp)
  apply hc.eventually
  apply IsOpen.mem_nhds Units.isOpen
  rw [(central_derivative l h).fderiv]
  exact (shear l (p z)).toUnit.isUnit

end DiskMotion

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
