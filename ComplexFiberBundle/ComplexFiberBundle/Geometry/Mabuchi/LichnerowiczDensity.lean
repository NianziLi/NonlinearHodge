import ComplexFiberBundle.Geometry.Mabuchi.WeakLichnerowiczEquation
import ComplexFiberBundle.Geometry.Mabuchi.RangeSeparation

/-!
# Approximation by the Lichnerowicz range

For a continuous target it suffices to test the pairing on smooth real
holomorphic gradient potentials. This step uses the smoothness theorem
for bounded weak null solutions and the finite Kähler volume.
-/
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
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y] {om : Forms n Y} (ho : Kahler om)

private def smoothImage : Scalar n Y →ₗ[ℝ] (Y → ℝ) where
  toFun v := (RealGradient.lich ho v).val
  map_add' v w := by rw [map_add]; rfl
  map_smul' a v := by rw [map_smul]; rfl

theorem approximation_of_regular_kernel
    (regular : ∀ {u : Y → ℝ}, Measurable u → ∀ {C : ℝ}, (∀ y, |u y| ≤ C) →
      WeakKernel ho u → ∃ v : Scalar n Y, u =ᵐ[kahlerVolume om] v.val ∧
      ∀ c, ContDiffOn ℂ ∞ ((RealGradient.gradOf ho v).W c) c.dom)
    {f : Y → ℝ} (hf : Continuous f)
    (h : ∀ v : Scalar n Y, (∀ c, ContDiffOn ℂ ∞ ((RealGradient.gradOf ho v).W c) c.dom) →
      (∫ y, f y * v.val y ∂kahlerVolume om) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Scalar n Y, (∫ y, |f y - (RealGradient.lich ho v).val y| ∂kahlerVolume om) < ε := by
  let _ : IsFiniteMeasure (kahlerVolume om) := volume_finite ho
  have hA (v : Scalar n Y) : MemLp (smoothImage ho v) 2 (kahlerVolume om) :=
    (RealGradient.lich ho v).property.1.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply approximate_range (kahlerVolume om) (smoothImage ho) hA f
    (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) _ ε hε
  intro u hu hb hw
  obtain ⟨C,hC⟩ := hb
  obtain ⟨v,he,hv⟩ := regular hu hC hw
  refine Eq.trans ?_ (h v hv)
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy,mul_comm]

theorem density_moments
    (μ : Measure Y) (d : Y → ℝ) (hd : Continuous d)
    (den : ∀ v : Y → ℝ, Continuous v → (∫ y, v y ∂μ) = ∫ y, d y * v y ∂kahlerVolume om)
    (h : ∀ v : Scalar n Y, (∀ c, ContDiffOn ℂ ∞ ((RealGradient.gradOf ho v).W c) c.dom) →
      (∫ y, v.val y ∂μ) = ∫ y, v.val y ∂kahlerVolume om) :
    ∀ v : Scalar n Y, (∀ c, ContDiffOn ℂ ∞ ((RealGradient.gradOf ho v).W c) c.dom) →
      (∫ y, (d y - 1) * v.val y ∂kahlerVolume om) = 0 := by
  intro v hv
  have he := (den v.val v.property.1).symm.trans (h v hv)
  simp_rw [sub_mul,one_mul]
  exact (integral_sub (poissonIntegrable ho (hd.mul v.property.1))
    (poissonIntegrable ho v.property.1)).trans (sub_eq_zero.mpr he)

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
end
