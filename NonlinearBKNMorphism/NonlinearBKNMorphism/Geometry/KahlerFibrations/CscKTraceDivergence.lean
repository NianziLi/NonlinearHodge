import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKCartan

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

theorem wdiv_trace {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) {W : Coord n → Coord n} (hw : ContDiffAt ℝ ∞ W x) :
    wdiv (om c) W x = traceA (om c x) (localExterior (fun z => om c z (W z)) x) := by
  obtain ⟨e, _, he⟩ := smoothAdaptedChartFrame ho c
  have hh := (ho.1 c).2.2 x hx
  have hp := localDensity_pos (om c x) hh.2.2.1
  have hd := ((densityContDiffAt (ho.1 c) c.openDom hx).differentiableAt
    (by simp)).hasFDerivAt.log hp.ne'
  have hlog : fderiv ℝ (logDens (om c)) x (W x) =
      ∑ j, fderiv ℝ (om c) x (W x) (e x j) (Complex.I • e x j) := by
    unfold logDens
    rw [hd.fderiv,smul_apply,smul_eq_mul,density_direction (ho.1 c)
      c.openDom hx (he x hx),← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  have htr := adaptedRealTrace hh.1 hh.2.1 (he x hx) (fderiv ℝ W x).toLinearMap
  have hB (a : Coord n) : localExterior (fun z => om c z (W z)) x a a = 0 := by
    rw [localExterior,altJet_apply,sub_self]
  rw [wdiv,hlog,traceA,contraction_formula ho c hx _ hB (he x hx)]
  change (∑ i, (realFrame n).coord i ((fderiv ℝ W x).toLinearMap (realFrame n i))) + _ = _
  rw [htr,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cartan_kahler c.openDom hx (ho.1 c) (hw.differentiableAt (by simp))]
  have ha := hh.1 (e x j + fderiv ℝ W x (Complex.I • e x j))
  simp only [map_add,add_apply,hh.1,add_zero,zero_add] at ha
  simp only [ContinuousLinearMap.coe_coe]
  linarith only [ha]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
