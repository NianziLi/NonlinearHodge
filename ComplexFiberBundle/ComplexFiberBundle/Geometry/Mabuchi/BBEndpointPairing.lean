import ComplexFiberBundle.Geometry.Mabuchi.BBEntropy
import ComplexFiberBundle.Geometry.Mabuchi.AxisOrbitPotential

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open OrbitMinimum Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω P Q : Forms n Y} {p q v w : Y → ℝ}

/-- Restrict a joint uniform limit to the time slice through its endpoint. -/
theorem restrict_to_endpoint {X : Type} {U : ℕ → ℝ → X → ℝ} {u : X → ℝ} {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1)
    (h : TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) u
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s)) :
    TendstoUniformly (fun j => U j s) u atTop := by
  intro a ha
  obtain ⟨I,hI,T,hT,he⟩ := Filter.mem_prod_iff.mp (h a ha)
  filter_upwards [hI] with j hj
  exact he (show (j,s) ∈ I ×ˢ T from ⟨hj,mem_of_mem_nhdsWithin hs hT⟩)

/-- Choose a common truncation so that it does not alter the limiting
logarithmic density at either endpoint. -/
theorem endpoint_cutoff (hΩ : Kahler Ω) (hp : RepresentsForm Ω P p)
    (hq : RepresentsForm Ω Q q) (C : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ y, -A - C * p y ≤ Real.log (volumeRatio Ω P y)) ∧
      (∀ y, -A - C * q y ≤ Real.log (volumeRatio Ω Q y)) := by
  have hb {D : Forms n Y} {u : Y → ℝ} (hu : RepresentsForm Ω D u) :
      ∃ B : ℝ, ∀ y, -Real.log (volumeRatio Ω D y) - C * u y ≤ B := by
    obtain ⟨hr,hpos,_⟩ := volumeRatio_volumeOf hΩ hu.2.1
    have hc : Continuous (fun y => -Real.log (volumeRatio Ω D y) - C * u y) :=
      (hr.1.log (fun y => (hpos y).ne')).neg.sub (continuous_const.mul hu.1.1)
    obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image hc.continuousOn
    exact ⟨B,fun y => hB (mem_image_of_mem _ (mem_univ y))⟩
  obtain ⟨B,hB⟩ := hb hp
  obtain ⟨D,hD⟩ := hb hq
  let A := max 0 (max B D)
  refine ⟨A,le_max_left _ _,?_,?_⟩
  · intro y
    have hy : B ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [hB y,hy]
  · intro y
    have hy : D ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [hD y,hy]

theorem self_ricci (hP : Kahler P) : KEnergy.ricciTrace P P = globalScalar P := by
  funext y
  obtain ⟨c,hc,hy⟩ := smoothPatchCover (n := n) y
  obtain ⟨hz,he,_⟩ := readSpec c hy
  rw [← he,KEnergy.ricci_in_chart hP hP c hz,globalScalar_in_chart hP c hz,scalar]

/-- Decompose the supported variation into ordinary and Ricci weighted measures. -/
theorem split_ricci_pairing (hP : Kahler P) (hQ : Kahler Q)
    (hv : Continuous v) (r : ℝ) :
    (∫ y, (r - KEnergy.ricciTrace P Q y) * v y ∂kahlerVolume Q) =
      r * (∫ y, v y ∂kahlerVolume Q) -
        (∫ y, v y * KEnergy.ricciTrace P Q y ∂kahlerVolume Q) := by
  rw [← dV_eq_kahlerVolume hQ,← volumeOf_eq_dV hQ]
  let _ := Orbit.volume_finite hQ
  have hi : Integrable (fun y => r * v y) (volumeOf Q) :=
    (continuous_const.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun y => v y * KEnergy.ricciTrace P Q y) (volumeOf Q) :=
    (hv.mul (KEnergy.ricci_continuous hP hQ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul,← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with y
  ring


end ComplexFiberBundle.Geometry.Mabuchi.BB
end
