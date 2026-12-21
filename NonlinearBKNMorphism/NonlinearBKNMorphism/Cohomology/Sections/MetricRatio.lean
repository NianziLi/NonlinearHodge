import NonlinearBKNMorphism.Analysis.Bochner.MetricVolume
import Batteries.Tactic.OpenPrivate

/-!
# Comparing metric volume measures

The same absolute Jacobian multiplies both metric densities on each
overlap. Their quotient is a positive continuous function, and weighting
the first metric volume by it recovers the second metric volume.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.MetricTensor

open Filter Set MeasureTheory TopologicalSpace
open scoped Manifold Topology ContDiff ENNReal

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g h : MetricTensor B S) (b : Module.Basis ι ℝ B) (n : ℕ)

/-- The density of the volume for h relative to that for g. -/
def ratio (s : S) : ℝ := h.density b n s s / g.density b n s s

theorem ratio_pos (s : S) : 0 < g.ratio h b n s :=
  div_pos (h.density_pos b n s s (mem_chart_source _ _))
    (g.density_pos b n s s (mem_chart_source _ _))

theorem ratio_eq (p s : S) (hs : s ∈ (chartAt B p).source) :
    g.ratio h b n s = h.density b n p s / g.density b n p s := by
  have hx : s ∈ (chartAt B s).source := mem_chart_source _ _
  unfold ratio
  rw [div_eq_div_iff (g.density_pos b n s s hx).ne' (g.density_pos b n p s hs).ne',
    h.density_change b n s p s hx hs, g.density_change b n s p s hx hs]
  ring

theorem ratio_continuous : Continuous (g.ratio h b n) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hs := (chartAt B s).open_source.mem_nhds (mem_chart_source B s)
  have hc := ((h.density_continuous b n s).continuousAt hs).div
    ((g.density_continuous b n s).continuousAt hs)
    (g.density_pos b n s s (mem_chart_source B s)).ne'
  exact hc.congr_of_eventuallyEq (eventually_of_mem hs (fun t ht => g.ratio_eq h b n s t ht))

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]

open private map_with_weight from NonlinearBKNMorphism.Analysis.Bochner.MetricVolume

private theorem chartMeasure_withDensity (p : S) :
    h.chartMeasure b n p = (g.chartMeasure b n p).withDensity
      (fun s => ENNReal.ofReal (g.ratio h b n s)) := by
  let c := chartAt B p
  let μ := b.addHaar.restrict c.target
  let r := fun s => ENNReal.ofReal (g.ratio h b n s)
  have hm := c.open_target.measurableSet
  have hr : Measurable r := (ENNReal.continuous_ofReal.comp (g.ratio_continuous h b n)).measurable
  have hc : AEMeasurable c.symm μ := c.symm.continuousOn.aemeasurable hm
  have hg : AEMeasurable (g.weight b n p) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((g.density_continuous b n p).comp c.symm.continuousOn
        (fun _ hz => c.map_target hz)).aemeasurable hm)
  have he : h.weight b n p =ᵐ[μ] (g.weight b n p) * (r ∘ c.symm) := by
    filter_upwards [ae_restrict_mem (μ := b.addHaar) hm] with z hz
    have hs := c.map_target hz
    have hg' := g.density_pos b n p (c.symm z) hs
    change ENNReal.ofReal (h.density b n p (c.symm z)) =
      ENNReal.ofReal (g.density b n p (c.symm z)) * ENNReal.ofReal (g.ratio h b n (c.symm z))
    rw [g.ratio_eq h b n p _ hs, ← ENNReal.ofReal_mul hg'.le, mul_div_cancel₀ _ hg'.ne']
  unfold chartMeasure
  dsimp only
  rw [restrict_withDensity hm, restrict_withDensity hm, withDensity_congr_ae he,
    withDensity_mul₀ hg (hr.comp_aemeasurable hc)]
  exact map_with_weight (hc.mono_ac (withDensity_absolutelyContinuous _ _))
    hr.aemeasurable EventuallyEq.rfl

variable [FiniteDimensional ℝ B] [SecondCountableTopology S]

/-- The positive continuous density ratio realizes the change of volume
measure on the entire manifold. -/
theorem volume_withDensity :
    h.volume b n = (g.volume b n).withDensity (fun s => ENNReal.ofReal (g.ratio h b n s)) := by
  apply (h.existsUnique_volume b n).unique (h.volume_spec b n)
  intro p A hA hp
  let r := fun s => ENNReal.ofReal (g.ratio h b n s)
  have eq : ((g.volume b n).withDensity r).restrict (chartAt B p).source =
      h.chartMeasure b n p := by
    rw [restrict_withDensity (chartAt B p).open_source.measurableSet, g.restrict_volume,
      g.chartMeasure_withDensity h b n]
  rw [← eq, Measure.restrict_apply hA, inter_eq_self_of_subset_left hp]

/-- The measure change for a real integrand, with the common factorial
normalization retained in both metric volumes. -/
theorem integral_ratio (f : S → ℝ) :
    (∫ s, f s ∂h.volume b n) = ∫ s, g.ratio h b n s * f s ∂g.volume b n := by
  have hr : Measurable (fun s => ENNReal.ofReal (g.ratio h b n s)) :=
    (ENNReal.continuous_ofReal.comp (g.ratio_continuous h b n)).measurable
  rw [g.volume_withDensity h b n, integral_withDensity_eq_integral_toReal_smul hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (g.ratio_pos h b n _).le, smul_eq_mul]

end NonlinearBKNMorphism.Bochner.MetricTensor

