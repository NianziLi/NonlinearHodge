import ComplexFiberBundle.Geometry.KahlerFibrations.CscKTraceDivergence
import ComplexFiberBundle.Geometry.Mabuchi.KahlerFrameDeterminant

noncomputable section
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- The two real frames used for the volume and the curvature have
identical coordinate axes, hence identical traces. -/
theorem axisFrameTrace (P : EndR n) : frameTrace P = rTrace P := by
  have ha (i : AxisIndex n) : realFrame n i = axis i := by
    rw [realFrame,Module.Basis.map_apply,Pi.basisFun_apply]
    exact realAxes_ray i
  have hc (v : Coord n) (i : AxisIndex n) :
      (realAxes n).symm v i = (realFrame n).coord i v := by
    have h := congrArg (fun w => (realAxes n).symm w i) ((realFrame n).sum_repr v)
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,ha,axes_inverse,
      basisRay_apply,smul_eq_mul] at h
    simpa using h.symm
  unfold frameTrace rTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  change (realAxes n).symm (P (axis i)) i = _
  rw [hc,ha]

private lemma swapForm {A : Bilinear n} (ha : ∀ v, A v v = 0) (v w : Coord n) :
    A w v = - A v w := by
  have h := ha (v + w)
  simp only [map_add,add_apply,ha,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y}

/-- The first variation of the coefficient of the normalized top
exterior power in any alternating direction is the Kähler contraction
of that direction times the original coefficient. -/
theorem volume_trace (hΩ : Kahler Ω) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    (B : Bilinear n) (hB : ∀ a, B a a = 0) :
    fderiv ℝ volumeCoefficient (Ω c z) B = traceA (Ω c z) B * volumeCoefficient (Ω c z) := by
  have ha := (hΩ.1 c).2.2 z hz
  obtain ⟨L,hL⟩ := liftTangent ha.2.2.1 ((2 : ℝ)⁻¹ • B)
  let P : EndR n := L.toContinuousLinearMap
  have hp (v w : Coord n) : Ω c z (P v) w = (2 : ℝ)⁻¹ * B v w := hL v w
  have hframe : firstFrame (Ω c z) P = B := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [firstFrame_apply,swapForm ha.1 (P w) v,hp,hp,swapForm hB v w]
    ring
  have hvol := dVolume_frame (Ω c z) P
  rw [hframe,axisFrameTrace] at hvol
  rw [hvol]
  congr 1
  obtain ⟨e,_,he⟩ := smoothAdaptedChartFrame hΩ c
  have ht := adaptedRealTrace ha.1 ha.2.1 (he z hz) P.toLinearMap
  change (∑ i, (realFrame n).coord i (P.toLinearMap (realFrame n i))) = _
  rw [ht,traceA,contraction_formula hΩ c hz B hB (he z hz)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.coe_coe,hp,swapForm hB (e z i)]
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
