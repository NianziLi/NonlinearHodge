import ComplexFiberBundle.Geometry.Mabuchi.SegmentExistence
import ComplexFiberBundle.Geometry.Mabuchi.DeltaMaterial
import ComplexFiberBundle.Geometry.Mabuchi.DeltaEndpointSpeed

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection OrbitMinimum EndpointComparison WeakGeodesic

namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω P Q : Forms n Y} {p q : Y → ℝ} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

/-- A pointwise acceleration equation transports to the reference volume.
The equation itself supplies the needed continuity. -/
theorem acceleration_integral (hΩ : Kahler Ω) (hρ : ∀ t, Kahler (ρ t)) {t δ : ℝ}
    (hδ : ∀ y, D ρ U (timePotential U) t y * volumeRatio Ω (ρ t) y = δ) :
    (∫ y, D ρ U (timePotential U) t y ∂volumeOf (ρ t)) = δ * (volumeOf Ω).real univ := by
  obtain ⟨hs,hp,_,he⟩ := volumeRatio_volumeOf hΩ (hρ t)
  have hc : Continuous (D ρ U (timePotential U) t) := by
    have hv : D ρ U (timePotential U) t = fun y => δ / volumeRatio Ω (ρ t) y :=
      funext fun y => (eq_div_iff (hp y).ne').mpr (hδ y)
    rw [hv]
    exact continuous_const.div hs.1 fun y => (hp y).ne'
  rw [he _ hc]
  have hs' : (fun y => volumeRatio Ω (ρ t) y * D ρ U (timePotential U) t y) =
      fun _ : Y => δ := funext fun y => (mul_comm _ _).trans (hδ y)
  rw [hs',integral_const,smul_eq_mul,mul_comm]

/-- Choose one offset working for both endpoint densities and a uniform
upper bound valid for all positive perturbed paths with these endpoints. -/
theorem endpoint_bounds (hΩ : Kahler Ω) (hP : Kahler P) (hQ : Kahler Q)
    (hp : SmoothPotential (n := n) p) (hq : SmoothPotential (n := n) q) (C : ℝ) :
    ∃ A M : ℝ, (∀ y, 2 ≤ Real.log (volumeRatio Ω P y) + C * p y + A ∧
                     2 ≤ Real.log (volumeRatio Ω Q y) + C * q y + A) ∧
      ∀ δ U ρ, 0 < δ → DeltaPath Ω P Q p q δ U ρ →
        ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, U t y ≤ M := by
  have h₁ := volumeRatio_volumeOf hΩ hP
  have h₂ := volumeRatio_volumeOf hΩ hQ
  have hP' : Continuous (fun y => Real.log (volumeRatio Ω P y) + C * p y) :=
    (h₁.1.1.log fun y => (h₁.2.1 y).ne').add (continuous_const.mul hp.1)
  have hQ' : Continuous (fun y => Real.log (volumeRatio Ω Q y) + C * q y) :=
    (h₂.1.1.log fun y => (h₂.2.1 y).ne').add (continuous_const.mul hq.1)
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hP'.min hQ').continuousOn
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hp.1.max hq.1).continuousOn
  refine ⟨A+2,M,fun y => ?_,fun δ U ρ hd h t ht y => ?_⟩
  · have hb := hA y (mem_univ y)
    rw [Real.norm_eq_abs] at hb
    obtain ⟨hl,hr⟩ := le_min_iff.mp (abs_le.mp hb).1
    constructor <;> linarith
  · have hu := Aubin.delta_subgeodesic hΩ h.hU h.hρ h.he hd h.hδ
    rw [h.h0,h.h1] at hu
    refine (hu.le_chord ⟨ht.1.le,ht.2.le⟩ y).trans ?_
    have hb : max (p y) (q y) ≤ M := (le_abs_self _).trans (hM y (mem_univ y))
    unfold chord
    calc
      _ ≤ (1-t) * M + t * M :=
        add_le_add (mul_le_mul_of_nonneg_left (max_le_iff.mp hb).1 (sub_nonneg.mpr ht.2.le))
          (mul_le_mul_of_nonneg_left (max_le_iff.mp hb).2 ht.1.le)
      _ = M := by ring

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
