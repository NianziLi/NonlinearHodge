import ComplexFiberBundle.Geometry.Mabuchi.BBEndpointPairing
import ComplexFiberBundle.Geometry.Mabuchi.BBReferenceSupport
import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular
import ComplexFiberBundle.Geometry.Mabuchi.WeakSlopeEndpoint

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

variable {ρ : ℕ → ℝ → Forms n Y} {U : ℕ → ℝ → Y → ℝ} {r : ℝ}

/-- Weak variation inequality, including the two boundary values of
the truncated entropy. The same cutoff coefficient works for every test. -/
def WeakTestBound (Ω : Forms n Y) (ρ : ℕ → ℝ → Forms n Y) (U : ℕ → ℝ → Y → ℝ) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 ≤ A → ∀ χ : ℝ → ℝ, TimeTest χ → ∀ ε : ℝ,
    0 < ε → ∀ᶠ j in atTop,
      -ε ≤ (∫ t in (0:ℝ)..1, deriv (deriv χ) t * cutEntropy Ω (ρ j) (U j) A C t) +
        deriv χ 0 * cutEntropy Ω (ρ j) (U j) A C 0 -
        deriv χ 1 * cutEntropy Ω (ρ j) (U j) A C 1 -
        (∫ t in (0:ℝ)..1, deriv χ t * b Ω (ρ j) (U j) r t)

/-- The endpoint density limits suffice to identify the values of the truncated
entropy and its two affine supports. -/
theorem weak_order_of_limits {a₀ a₁ : ℝ}
    (hp : RepresentsForm Ω P p) (hq : RepresentsForm Ω Q q)
    (hU : ∀ j, PotentialPath Ω (ρ j) (U j))
    (hu₀ : TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) p (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0))
    (hu₁ : TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) q (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1))
    (hd₀ : TendstoUniformly (fun j => volumeRatio Ω (ρ j 0)) (volumeRatio Ω P) atTop)
    (hd₁ : TendstoUniformly (fun j => volumeRatio Ω (ρ j 1)) (volumeRatio Ω Q) atTop)
    (h₀ : Tendsto (fun z : ℕ × ℝ =>
        deriv (entropySupport Ω P (ρ z.1)) z.2 + b Ω (ρ z.1) (U z.1) r z.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0) (𝓝 a₀))
    (h₁ : Tendsto (fun z : ℕ × ℝ =>
        deriv (entropySupport Ω Q (ρ z.1)) z.2 + b Ω (ρ z.1) (U z.1) r z.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1) (𝓝 a₁))
    (ht : WeakTestBound Ω ρ U r) : a₀ ≤ a₁ := by
  have hΩ := (hU 0).base
  have hP := hp.2.1
  have hQ := hq.2.1
  obtain ⟨C,_,htest⟩ := ht
  obtain ⟨A,hA,hAp,hAq⟩ := endpoint_cutoff hΩ hp hq C
  have u₀ : TendstoUniformly (fun j => U j 0) p atTop :=
    restrict_to_endpoint (U := U) (s := 0) ⟨le_rfl,zero_le_one⟩ hu₀
  have u₁ : TendstoUniformly (fun j => U j 1) q atTop :=
    restrict_to_endpoint (U := U) (s := 1) ⟨zero_le_one,le_rfl⟩ hu₁
  have hc (t : ℝ) (j : ℕ) : Continuous (U j t) :=
    (smoothSlice (hU j).smooth (t := t) univ_mem).1
  have hf₀ := tendsto_cutEntropy (ρj := ρ) (Uj := U) (t := 0)
    hΩ hP (fun j => (hU j).positive 0) (hc 0) u₀ hd₀ hAp
  have hf₁ := tendsto_cutEntropy (ρj := ρ) (Uj := U) (t := 1)
    hΩ hQ (fun j => (hU j).positive 1) (hc 1) u₁ hd₁ hAq
  have hl₀ := tendsto_entropySupport (ρj := ρ) (t := 0)
    hΩ hP (fun j => (hU j).positive 0) hd₀
  have hr₁ := tendsto_entropySupport (ρj := ρ) (t := 1)
    hΩ hQ (fun j => (hU j).positive 1) hd₁
  refine slope_endpoint (f := fun j => cutEntropy Ω (ρ j) (U j) A C)
    (b := fun j => b Ω (ρ j) (U j) r) (l := fun j => entropySupport Ω P (ρ j))
    (r := fun j => entropySupport Ω Q (ρ j)) ?_ ?_ ?_ ?_ ?_ ?_ hf₀ hf₁ hl₀ hr₁ h₀ h₁ ?_
  · exact fun j => (continuous_cutEntropy hΩ (hU j).smooth
      (hU j).positive (hU j).regular A C).continuousOn
  · exact fun j => (b_continuous hΩ (hU j).smooth (hU j).positive
      (hU j).regular r).continuousOn
  · exact fun j => (smooth_entropySupport hΩ hP (hU j).positive
      (hU j).regular).of_le (by simp)
  · exact fun j => (smooth_entropySupport hΩ hQ (hU j).positive
      (hU j).regular).of_le (by simp)
  · exact fun j t _ => entropySupport_le hΩ hP (hU j).smooth (hU j).positive A C t
  · exact fun j t _ => entropySupport_le hΩ hQ (hU j).smooth (hU j).positive A C t
  · exact fun χ hs hn hl hr => htest A hA χ ⟨hs,hn,hl,hr⟩


end ComplexFiberBundle.Geometry.Mabuchi.BB
end
