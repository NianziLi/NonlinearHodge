import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczLocalOperator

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

namespace LocalLich
open scoped ENNReal

variable [BorelSpace Y] (ho : Kahler om)

include ho in
/-- Change of variables for a measurable weight. No continuity of a
distributional solution is used. -/
theorem measurable_patch_integral (c : Patch n Y)
    {g : Y → ℝ} (hg : Measurable g) (h0 : ∀ y ∉ c.param '' c.dom, g y = 0) :
    (∫ y, g y ∂kahlerVolume om) =
      ∫ z in c.dom, symplecticDensity (om c z) • g (c.param z) ∂chartLebesgue n := by
  let ν := (chartLebesgue n).restrict c.dom
  let D := fun z => ENNReal.ofReal (symplecticDensity (om c z))
  have hρ : ContinuousOn (fun z => symplecticDensity (om c z)) c.dom := fun z hz =>
    (smooth_density_at ho c hz).continuousAt.continuousWithinAt
  have hD : AEMeasurable D ν := (hρ.aemeasurable c.openDom.measurableSet).ennreal_ofReal
  have hc : ContinuousOn c.param c.dom := fun z hz =>
    (c.hol z hz).continuousAt.continuousWithinAt
  have hm : AEMeasurable c.param (ν.withDensity D) :=
    (hc.aemeasurable c.openDom.measurableSet).mono_ac (withDensity_absolutelyContinuous ν D)
  have hp : (kahlerVolume om).restrict (c.param '' c.dom) = Measure.map c.param (ν.withDensity D) := by
    ext S hS
    have he : c.dom ∩ c.param ⁻¹' (S ∩ c.param '' c.dom) = c.param ⁻¹' S ∩ c.dom := by
      ext z
      exact ⟨fun hz => ⟨hz.2.1,hz.1⟩,fun hz => ⟨hz.2,hz.1,mem_image_of_mem _ hz.2⟩⟩
    rw [Measure.restrict_apply hS,
      volume_in_chart ho c (hS.inter c.openImage.measurableSet) inter_subset_right,he,
      Measure.map_apply_of_aemeasurable hm hS, withDensity_apply']
    unfold ν
    rw [Measure.restrict_restrict' c.openDom.measurableSet]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, hp,
    integral_map hm hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hD (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.openDom.measurableSet] with z hz
  simp only [D,ENNReal.toReal_ofReal (density_pos_at ho c hz).le]

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

def WeakKernel (u : Y → ℝ) : Prop :=
  ∀ v : Scalar n Y, (∫ y, u y * (RealGradient.lich ho v).val y ∂kahlerVolume om) = 0

/-- The local weak Lichnerowicz equation, for arbitrary compactly
supported tests. In particular it applies to measurable bounded weights. -/
theorem distributional_equation {u : Y → ℝ} (hu : Measurable u) (h : WeakKernel ho u)
    (c : Patch n Y) {f : Coord n → ℝ} (hf : Test c f) :
    (∫ z in c.dom, u (c.param z) *
      (symplecticDensity (om c z) * op (om c) f z) ∂chartLebesgue n) = 0 := by
  obtain ⟨v,he,h0⟩ := scalar_of_test c hf
  have hv := h v
  have hm : Measurable (fun y => u y * (RealGradient.lich ho v).val y) := hu.mul (RealGradient.lich ho v).property.1.measurable
  have hz (y : Y) (hy : y ∉ c.param '' c.dom) :
      u y * (RealGradient.lich ho v).val y = 0 := by
    rw [vanish_outside ho v (h0 y hy),mul_zero]
  rw [measurable_patch_integral ho c hm hz] at hv
  refine Eq.trans ?_ hv
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.openDom.measurableSet] with z hzc
  have he' : v.val ∘ c.param =ᶠ[𝓝 z] f := by
    filter_upwards [c.openDom.mem_nhds hzc] with t ht using he t ht
  rw [op_in_chart ho v c hzc he',smul_eq_mul,mul_left_comm]

end LocalLich
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
