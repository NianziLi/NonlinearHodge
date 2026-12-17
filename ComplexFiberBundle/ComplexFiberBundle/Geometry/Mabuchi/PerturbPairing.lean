import ComplexFiberBundle.Geometry.Mabuchi.PerturbErrorBounds
import ComplexFiberBundle.Geometry.Mabuchi.EndpointPairing
import ComplexFiberBundle.Geometry.Mabuchi.KahlerDensityApproximation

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
  {A η : Forms n Y} {r : ℝ}

open EndpointComparison

/-- A single smooth direction controls every bounded measurable
velocity. This direction is fixed before the positive time is taken small. -/
theorem perturb_pairing_nonneg (hA : Kahler A) (hη : Kahler η)
    (hr : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (A c) x = r)
    (ha : ∀ (u : Scalar n Y) (Z : Patch n Y → Coord n → Coord n),
      (∀ c, ∀ z ∈ c.dom, ∀ v, A c z (Z c z) (Complex.I • v) =
        fderiv ℝ (u.val ∘ c.param) z v) →
      (∀ p, ContDiffOn ℂ ∞ (Z p) p.dom) →
      (∫ y, u.val y ∂kahlerVolume η) = ∫ y, u.val y ∂kahlerVolume A)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ a : Scalar n Y, ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → ∀ v : Y → ℝ,
      AEStronglyMeasurable v (kahlerVolume A) → (∀ y, |v y| ≤ M) →
      |(∫ y, (r - globalScalar (perturbForm A a (-s)) y) * v y
        ∂kahlerVolume (perturbForm A a (-s))) +
        s * ((∫ y, v y ∂kahlerVolume η) -
          (∫ y, v y ∂kahlerVolume (perturbForm A a (-s))))| ≤ s * ε := by
  let δ := ε / (3*M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδ' : 3*M*δ ≤ ε := by
    calc
      _ ≤ (3*M+1)*δ := by gcongr; linarith
      _ = ε := by unfold δ; rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨d,_,hp,hd,_,happrox⟩ := LocalLich.kahler_density_approximation hA hη ha
  obtain ⟨a,ha'⟩ := happrox δ hδ
  refine ⟨a,?_⟩
  have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    have h := (continuousAt_id (x := (0:ℝ))).neg.tendsto
    change Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 (-(0:ℝ))) at h
    rwa [neg_zero] at h
  filter_upwards [hn.eventually (perturbForm_regular hA a),
    hn.eventually (perturb_error_bounds hA hr a hδ)] with s hs hres hs' v hv hb
  let : IsFiniteMeasure (kahlerVolume A) := volume_finite hA
  let : IsFiniteMeasure (kahlerVolume η) := volume_finite hη
  have hk : Kahler (perturbForm A a (-s)) := hs.2.1
  let : IsFiniteMeasure (kahlerVolume (perturbForm A a (-s))) := volume_finite hk
  let _ := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  obtain ⟨_,hρ,hρ'⟩ := volumeRatio_spec hA hk
  have hF : Continuous (fun y => r - globalScalar (perturbForm A a (-s)) y) :=
    continuous_const.sub (globalScalar_continuous hk)
  have hres' := hres.1
  rw [abs_neg,abs_of_pos hs'] at hres'
  exact (negative_time_pairing hd hp hρ' hρ hF (RealGradient.lich hA a).property.1
    hv hM hb hs' hres' ha'.le hres.2).trans (mul_le_mul_of_nonneg_left hδ' hs'.le)

theorem perturb_pairing (hA : Kahler A) (hη : Kahler η)
    (hr : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (A c) x = r)
    (ha : ∀ (u : Scalar n Y) (Z : Patch n Y → Coord n → Coord n),
      (∀ c, ∀ z ∈ c.dom, ∀ v, A c z (Z c z) (Complex.I • v) =
        fderiv ℝ (u.val ∘ c.param) z v) →
      (∀ p, ContDiffOn ℂ ∞ (Z p) p.dom) →
      (∫ y, u.val y ∂kahlerVolume η) = ∫ y, u.val y ∂kahlerVolume A)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    ∃ a : Scalar n Y, ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → ∀ v : Y → ℝ,
      AEStronglyMeasurable v (kahlerVolume A) → (∀ y, |v y| ≤ M) →
      |(∫ y, (r - globalScalar (perturbForm A a (-s)) y) * v y
        ∂kahlerVolume (perturbForm A a (-s))) +
        s * ((∫ y, v y ∂kahlerVolume η) -
          (∫ y, v y ∂kahlerVolume (perturbForm A a (-s))))| ≤ s * ε  :=
  perturb_pairing_nonneg hA hη hr ha hε hM.le

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
