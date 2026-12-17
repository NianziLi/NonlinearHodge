import ComplexFiberBundle.Geometry.HodgeVariation.InteriorCauchyCorrection
import ComplexFiberBundle.Geometry.HodgeVariation.BoundedDiskCauchySolver

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open LocalDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


abbrev Vec (d : ℕ) := Fin d → ℂ
abbrev Maps (d : ℕ) := C(↥Disk,Vec d)
variable {d : ℕ}

def atZero : ↥Disk := ⟨0,mem_closedBall_self zero_le_one⟩

def constMap : Vec d →L[ℝ] Maps d where
  toFun v := ContinuousMap.const _ v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst

def coordMap (i : Fin d) : Maps d →L[ℝ] C(↥Disk,ℂ) where
  toFun v := ⟨fun z => v z i,(continuous_apply i).comp v.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : Maps d × ↥Disk => x.1 x.2 i)
    fun_prop

def fullSol (q : Maps d) (z : ℂ) : Vec d :=
  fun i => transform cauchyKernel (extend (coordMap i q)) z

theorem fullSol_continuous (q : Maps d) : Continuous (fullSol q) := by
  refine continuous_pi fun i => ?_
  exact (extend_compact (coordMap i q)).continuous_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_cauchyKernel
    (extend_continuous (coordMap i q))

def vectorSol : Maps d →L[ℝ] Maps d where
  toFun q := ⟨fun z => fullSol q z.val,(fullSol_continuous q).comp continuous_subtype_val⟩
  map_add' := by
    intro q v
    ext z i
    change solver (coordMap i (q + v)) z = solver (coordMap i q) z + solver (coordMap i v) z
    rw [map_add,map_add,ContinuousMap.add_apply]
  map_smul' := by
    intro r q
    ext z i
    change (solver.restrictScalars ℝ) (coordMap i (r • q)) z =
      r • (solver.restrictScalars ℝ) (coordMap i q) z
    rw [map_smul,map_smul,ContinuousMap.smul_apply]
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    refine continuous_pi fun i => ?_
    change Continuous (fun x : Maps d × ↥Disk => solver (coordMap i x.1) x.2)
    fun_prop

theorem vectorSol_apply (q : Maps d) (z : ↥Disk) :
    vectorSol q z = fullSol q z.val := rfl

def normalizedSol : Maps d →L[ℝ] Maps d :=
  vectorSol - constMap.comp ((ContinuousMap.evalCLM ℝ atZero).comp vectorSol)

theorem normalizedSol_apply (q : Maps d) (z : ↥Disk) :
    normalizedSol q z = fullSol q z.val - fullSol q 0 := rfl

def smallCut : ContDiffBump (0 : ℂ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

theorem cut_vanish {t z : ℂ} (ht : ‖t‖ < 1/4) (hz : 1 ≤ ‖z‖) :
    smallCut (z+t) = 0 := by
  apply smallCut.zero_of_le_dist
  rw [dist_zero_right]
  change (1:ℝ)/2 ≤ _
  have hh := norm_sub_le (z+t) t
  rw [add_sub_cancel_right] at hh
  linarith

/-- The cut-off is supported away from the boundary, so the scalar
extension used by the disk solver is exactly the required global function. -/
theorem extend_formula (q : Maps d) (V : ℂ → Vec d)
    {t : ℂ} (ht : ‖t‖ < 1/4) (hq : ∀ z : ↥Disk, q z = smallCut (z.val+t) • V (z.val+t))
    (z : ℂ) (i : Fin d) :
    extend (coordMap i q) z = smallCut (z+t) • V (z+t) i := by
  by_cases hz : z ∈ Disk
  · rw [show extend (coordMap i q) z = q ⟨z,hz⟩ i from extend_coe _ ⟨z,hz⟩,hq]
    rfl
  · have hz' : 1 ≤ ‖z‖ := (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)).le
    have hc : 1 ≤ ‖(clamp z).val‖ := by
      change 1 ≤ ‖(max 1 ‖z‖)⁻¹ • z‖
      rw [max_eq_right hz',norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
        inv_mul_cancel₀ (by linarith : ‖z‖ ≠ 0)]
    change cut z • q (clamp z) i = _
    rw [hq,cut_vanish ht hc,cut_vanish ht hz',zero_smul,zero_smul,Pi.zero_apply,smul_zero]

/-- Translation commutes with the Cauchy integral for these supported
right-hand sides, including when its argument leaves the closed disk. -/
theorem vectorSol_translate {q v : Maps d} (V : ℂ → Vec d)
    {t : ℂ} (ht : ‖t‖ < 1/4)
    (hq : ∀ z : ↥Disk, q z = smallCut z.val • V z.val)
    (hv : ∀ z : ↥Disk, v z = smallCut (z.val+t) • V (z.val+t))
    (z : ↥Disk) : vectorSol v z = fullSol q (z.val+t) := by
  funext i
  have h0 : ‖(0:ℂ)‖ < 1/4 := by norm_num
  have hq' : ∀ w : ↥Disk, q w = smallCut (w.val+0) • V (w.val+0) := by simpa only [add_zero] using hq
  change (∫ y, cauchyKernel y * extend (coordMap i v) (z.val-y)) =
    ∫ y, cauchyKernel y * extend (coordMap i q) (z.val+t-y)
  apply integral_congr_ae
  filter_upwards with y
  rw [extend_formula v V ht hv,extend_formula q V h0 hq',add_zero,
    show z.val-y+t = z.val+t-y by ring]

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
