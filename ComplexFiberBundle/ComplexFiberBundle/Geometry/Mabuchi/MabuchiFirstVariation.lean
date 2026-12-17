import ComplexFiberBundle.Geometry.Mabuchi.MabuchiEntropy

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.Mabuchi.KEnergy

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A R : Forms n Y} {u v : Y → ℝ}

variable {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

/-- Smooth Mabuchi K-energy in the class of Ω. The coefficient k will be
the scalar curvature average, and no division by the total volume is made. -/
def energy (Ω : Forms n Y) (k : ℝ) (u : Y → ℝ) : ℝ :=
  let A := deformed Ω (1/2) u
  entropy Ω A + k * AM Ω u - ricciTerm Ω A u

omit [CompactSpace Y] [T2Space Y] in
theorem energy_eq (hΩ : Kahler Ω) (hA : Kahler A)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (k : ℝ) :
    energy Ω k u = entropy Ω A + k * AM Ω u - ricciTerm Ω A u := by
  unfold energy
  rw [← blend_eq hΩ hA he 1,blend_one]

lemma integrable_volume (hA : Kahler A) (hu : Continuous u) :
    Integrable u (volumeOf A) := by
  rw [volumeOf_eq_dV hA]
  exact continuous_integrable hA hu

private lemma combine (hΩ : Kahler Ω) (hA : Kahler A) (hu : Continuous u) (k : ℝ) :
    (∫ y, (ricciTrace Ω A y - globalScalar A y) * u y ∂volumeOf A) +
      k * (∫ y, u y ∂volumeOf A) - (∫ y, ricciTrace Ω A y * u y ∂volumeOf A) =
      ∫ y, (k - globalScalar A y) * u y ∂volumeOf A := by
  have hR := ricci_continuous hΩ hA
  have hS := globalScalar_continuous hA
  have h₁ : Integrable (fun y => (ricciTrace Ω A y - globalScalar A y) * u y) (volumeOf A) :=
    integrable_volume hA ((hR.sub hS).mul hu)
  have h₂ : Integrable (fun y => k * u y) (volumeOf A) :=
    integrable_volume hA (continuous_const.mul hu)
  have h₃ : Integrable (fun y => ricciTrace Ω A y * u y) (volumeOf A) :=
    integrable_volume hA (hR.mul hu)
  have h₄ : Integrable (fun y => (ricciTrace Ω A y - globalScalar A y) * u y + k * u y)
      (volumeOf A) := h₁.add h₂
  rw [← integral_const_mul,← integral_add h₁ h₂,← integral_sub h₄ h₃]
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- The one-form obtained by differentiating the entropy, the
Aubin–Mabuchi energy, and the Ricci energy of the reference metric. -/
theorem energy_deriv (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t k : ℝ) :
    HasDerivAt (fun r => energy Ω k (U r))
      (∫ y, (k - globalScalar (ρ t) y) * timePotential U t y ∂volumeOf (ρ t)) t := by
  have h := ((entropy_deriv hΩ hU hρ hr he t).add
    ((AM_deriv hΩ hU hρ hr he t).const_mul k)).sub (ricci_deriv hΩ hU hρ hr he t)
  rw [combine hΩ (hρ t) (smoothTime hU (t := t) univ_mem).1 k] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall (fun r => energy_eq hΩ (hρ r) (he r) k))

theorem energy_critical (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {t k : ℝ} (hc : ∀ y, globalScalar (ρ t) y = k) :
    HasDerivAt (fun r => energy Ω k (U r)) 0 t := by
  simpa only [hc,sub_self,zero_mul,integral_zero] using energy_deriv hΩ hU hρ hr he t k

end ComplexFiberBundle.Geometry.Mabuchi.KEnergy
end
