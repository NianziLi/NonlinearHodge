import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczChart
import ComplexFiberBundle.Geometry.Mabuchi.BesselLocalSmooth
import ComplexFiberBundle.Geometry.Mabuchi.PatchwiseSmoothScalar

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

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open ComplexFiberBundle.Analysis.Elliptic
namespace LocalLich

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  (ho : Kahler om) {u : Y → ℝ}

/-- Every square-integrable distributional solution is a smooth
holomorphy potential. -/
theorem smooth_of_weakKernel_L2 (hu : Measurable u) (hu₂ : MemLp u 2 (kahlerVolume om))
    (h : WeakKernel ho u) :
    ∃ v : Scalar n Y, u =ᵐ[kahlerVolume om] v.val ∧
      ∀ c, ContDiffOn ℂ ∞ ((RealGradient.gradOf ho v).W c) c.dom := by
  have hl (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
      ∃ (V : Set (Coord n)) (f : Coord n → ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ c.dom ∧
        ContDiffOn ℝ ∞ f V ∧ u ∘ c.param =ᵐ[(chartLebesgue n).restrict V] f := by
    obtain ⟨U,b,P,Q,R,S,hU,hxU,hs,hP,hQ,hR,hS,hI,hmem,he⟩ :=
      local_data ho hu hu₂ h c x hx
    obtain ⟨V,g,hV,hxV,hvu,hg,hg'⟩ := Bessel.weak_smooth_near b (chartLebesgue n)
      hU hxU hP hQ hR hS hI hmem he
    obtain ⟨f,hf,hf'⟩ := recover_scalar ho c hs hV hvu hg hg'
    exact ⟨V,f,hV,hxV,hvu.trans hs,hf,hf'⟩
  obtain ⟨v,hv⟩ := scalar_of_patchwise ho u hu hl
  have hk := (RealGradient.smooth_lichnerowicz ho v).2.2.2.2
  refine ⟨v,hv,hk.1.mp (hk.2.mp ?_)⟩
  intro w
  refine Eq.trans ?_ (h w)
  apply integral_congr_ae
  filter_upwards [hv] with y hy
  rw [hy]

theorem smooth_of_weakKernel (hu : Measurable u) {C : ℝ} (hC : ∀ y, |u y| ≤ C)
    (h : WeakKernel ho u) :
    ∃ v : Scalar n Y, u =ᵐ[kahlerVolume om] v.val ∧
      ∀ c, ContDiffOn ℂ ∞ ((RealGradient.gradOf ho v).W c) c.dom := by
  let : IsFiniteMeasure (kahlerVolume om) := volume_finite ho
  exact smooth_of_weakKernel_L2 ho hu (MemLp.of_bound hu.aestronglyMeasurable C
    (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hC y))) h

/-- The full square-integrable annihilator of the smooth range. -/
theorem weakKernel_iff_holomorphic (hu : Measurable u) (hu₂ : MemLp u 2 (kahlerVolume om)) :
    WeakKernel ho u ↔
    ∃ v : Scalar n Y, u =ᵐ[kahlerVolume om] v.val ∧
      ∀ c, ContDiffOn ℂ ∞ ((RealGradient.gradOf ho v).W c) c.dom := by
  refine ⟨smooth_of_weakKernel_L2 ho hu hu₂,?_⟩
  rintro ⟨v,hv,hg⟩ w
  have hk := (RealGradient.smooth_lichnerowicz ho v).2.2.2.2
  refine Eq.trans ?_ (hk.2.mpr (hk.1.mpr hg) w)
  apply integral_congr_ae
  filter_upwards [hv] with y hy
  rw [hy]

end LocalLich
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
