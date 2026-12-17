import ComplexFiberBundle.Geometry.HodgeVariation.RawHiggsPatch

noncomputable section
open Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw.Patch

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]

/-- Pullback through the smooth submersion coordinates gives smooth
real tensor fields on the entire chart domain. -/
theorem tensors_smooth (C : Patch B F E Z) (p : B × E) (hp : p ∈ C.c.source) :
    ContDiffAt ℝ ∞ C.K p ∧ ContDiffAt ℝ ∞ C.J p ∧ ContDiffAt ℝ ∞ C.Φ p := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  have ht := C.c.map_source hp
  have hc := C.smooth.contDiffAt (C.c.open_source.mem_nhds hp)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ C.c) p :=
    hc.fderiv_right (by simp)
  have hi : ContDiffAt ℝ ∞ (fderiv ℝ C.c.symm) (C.c p) :=
    (C.inverseSmooth.contDiffAt (C.c.open_target.mem_nhds ht)).fderiv_right (by simp)
  have hI : ContDiffAt ℝ ∞ C.I p := by
    unfold I
    exact (hi.comp p hc).clm_comp (contDiffAt_const.clm_comp hd)
  have ha : ContDiffAt ℝ ∞ C.a (C.c p) := by
    apply contDiffAt_of_eventually_differentiableAt
    filter_upwards [C.c.open_target.eventually_mem ht] with q hq
    exact C.hol.differentiableAt (C.c.open_target.mem_nhds hq)
  have ha' : ContDiffAt ℝ ∞ (fun q => (C.a (C.c q)).restrictScalars ℝ) p :=
    (ContinuousLinearMap.restrictScalarsL ℂ F Z ℝ ℝ).contDiff.contDiffAt.comp p (ha.comp p hc)
  unfold K J Φ
  exact ⟨contDiffAt_const.clm_comp (hI.clm_comp contDiffAt_const),
    contDiffAt_const.clm_comp (hI.clm_comp contDiffAt_const),
    ha'.clm_comp (contDiffAt_const.clm_comp (hd.clm_comp contDiffAt_const))⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw.Patch
end
