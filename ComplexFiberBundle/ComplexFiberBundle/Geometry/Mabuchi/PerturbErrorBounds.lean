import ComplexFiberBundle.Geometry.Mabuchi.ChartScalarRemainder
import ComplexFiberBundle.Geometry.Mabuchi.GlobalScalarCurvature

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open Asymptotics OrbitMinimum

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  (ho : Kahler om)

variable {r : ℝ} (hr : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (om c) x = r)

include hr in
/-- Uniform first-order approximation on the whole compact manifold,
including both signs of the parameter. -/
theorem perturb_error_uniform (a : Scalar n Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ y,
      |(r - globalScalar (perturbForm om a s) y) * volumeRatio om (perturbForm om a s) y -
        s * (RealGradient.lich ho a).val y| ≤ ε * |s| := by
  let F := fun s y =>
    (r - globalScalar (perturbForm om a s) y) * volumeRatio om (perturbForm om a s) y -
      s * (RealGradient.lich ho a).val y
  have h0 (y : Y) : F 0 y = 0 := by
    obtain ⟨c,x,hx,rfl⟩ := patch_cover (n := n) y
    simp only [F,perturbForm_zero ho a,globalScalar_in_chart ho c hx,hr c x hx,
      sub_self,zero_mul]
  have he (c : Patch n Y) (s : ℝ) (hk : Kahler (perturbForm om a s))
      (x : Coord n) (hx : x ∈ c.dom) :
      F s (c.param x) = chartScalarRemainder ho r a c s x := by
    simp only [F,globalScalar_in_chart hk c hx,chartScalarRemainder]
  refine patch_small_linear (n := n) h0 ?_ ?_ hε
  · intro c x hx
    apply (chartScalarRemainder_smooth ho r a c hx).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (perturbForm_regular ho a),
      continuousAt_snd.eventually (c.openDom.eventually_mem hx)] with q hq hq'
    exact he c q.1 hq.2.1 q.2 hq'
  · intro y
    obtain ⟨c,x,hx,rfl⟩ := patch_cover (n := n) y
    apply (chartScalarRemainder_deriv ho hr a c hx).congr_of_eventuallyEq
    filter_upwards [perturbForm_regular ho a] with s hs using he c s hs.2.1 x hx

include hr in
/-- The scalar residual against the initial Kähler measure is o(s)
in L¹. The volume quotient converges to one in the same norm. -/
theorem perturb_error_little (a : Scalar n Y) :
    ((fun s => ∫ y, |(r - globalScalar (perturbForm om a s) y) *
      volumeRatio om (perturbForm om a s) y - s * (RealGradient.lich ho a).val y|
      ∂kahlerVolume om) =o[𝓝 (0:ℝ)] (fun s => s)) ∧
    ((fun s => ∫ y, |volumeRatio om (perturbForm om a s) y - 1| ∂kahlerVolume om)
      =o[𝓝 (0:ℝ)] (fun _ => (1:ℝ))) := by
  let : IsFiniteMeasure (kahlerVolume om) := volume_finite ho
  refine ⟨?_,perturb_ratio_little ho a⟩
  exact little_integral (μ := kahlerVolume om) (g := fun s => s)
    (F := fun s y =>
      (r - globalScalar (perturbForm om a s) y) * volumeRatio om (perturbForm om a s) y -
        s * (RealGradient.lich ho a).val y)
    (fun _ hε => perturb_error_uniform ho hr a hε)

include hr in
theorem perturb_error_bounds (a : Scalar n Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      (∫ y, |(r - globalScalar (perturbForm om a s) y) * volumeRatio om (perturbForm om a s) y -
        s * (RealGradient.lich ho a).val y| ∂kahlerVolume om) ≤ ε * |s| ∧
      (∫ y, |volumeRatio om (perturbForm om a s) y - 1| ∂kahlerVolume om) ≤ ε := by
  obtain ⟨he,hv⟩ := perturb_error_little ho hr a
  filter_upwards [he.bound hε,hv.bound hε] with s hs ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_one,mul_one] at ht
  exact ⟨(le_abs_self _).trans hs,(le_abs_self _).trans ht⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
