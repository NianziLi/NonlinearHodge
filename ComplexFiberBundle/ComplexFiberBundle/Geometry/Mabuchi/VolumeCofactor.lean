import ComplexFiberBundle.Geometry.Mabuchi.PositiveMixedCoefficient
import ComplexFiberBundle.Geometry.Mabuchi.TraceLineBound

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection OrbitMinimum

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {A B : Forms n Y}


private theorem volume_scaled (s : ℝ) (D : Bilinear n) :
    volumeCoefficient (s • D) = s^n * volumeCoefficient D := by
  simp only [volumeCoefficient,smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _

private theorem volume_domination {C D : Bilinear n} (hc : RoofSemi C) (hd : RoofSemi D)
    {K : ℝ} (hk : 0 ≤ K) (h : ∀ w, C w (Complex.I • w) ≤ K * D w (Complex.I • w)) :
    volumeCoefficient C ≤ K^n * volumeCoefficient D := by
  have hm : RoofSemi (K • D) := by
    refine ⟨fun w => ?_,fun u w => ?_,fun w => ?_⟩
    · change K * D w w = 0
      rw [hd.alt,mul_zero]
    · exact congrArg (K * ·) (hd.inv u w)
    · exact mul_nonneg hk (hd.nonneg w)
  rw [← volume_scaled]
  exact hc.mono hm h

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {Ω : Forms n Y}

/-- A pointwise bound on the metric gives simultaneous upper bounds on
its volume ratio and its volume-weighted inverse trace, even without a
uniform positive lower bound on the metric. -/
theorem volume_cofactor_bound (hΩ : Kahler Ω) (hA : Kahler A)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ w, A c z w (Complex.I • w) ≤ K * Ω c z w (Complex.I • w)) :
    volumeRatio Ω A (c.param z) ≤ K^n ∧
      volumeRatio Ω A (c.param z) * Delta.trace A Ω (c.param z) ≤ (K+1)^n := by
  obtain ⟨ha,hj,hp,_⟩ := (hA.1 c).2.2 z hz
  obtain ⟨ho,hi,hq,_⟩ := (hΩ.1 c).2.2 z hz
  have hC := RoofSemi.of_pos ha hj hp
  have hD := RoofSemi.of_pos ho hi hq
  have hvol := positiveVolumeCoefficient _ ho hi hq
  rw [volumeRatio_chart hΩ hA c hz,Delta.trace_chart hA hΩ c hz]
  refine ⟨(div_le_iff₀ hvol).mpr (volume_domination hC hD hk h),?_⟩
  have hcd : RoofSemi (A c z + Ω c z) := by
    refine ⟨fun w => ?_,fun u w => ?_,fun w => add_nonneg (hC.nonneg w) (hD.nonneg w)⟩
    · change A c z w w + Ω c z w w = 0
      rw [ha,ho,zero_add]
    · exact congrArg₂ (· + ·) (hj u w) (hi u w)
  rw [mul_comm,← mul_div_assoc,← volume_trace hA c hz _ ho,div_le_iff₀ hvol]
  apply (cofactor_le_sum_volume hC hD).trans
  refine volume_domination hcd hD (by positivity) fun w => ?_
  change A c z w (Complex.I • w) + Ω c z w (Complex.I • w) ≤ _
  rw [add_mul,one_mul]
  exact add_le_add (h w) le_rfl

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
