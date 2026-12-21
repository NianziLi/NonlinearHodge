import NonlinearBKNMorphism.Analysis.Integration.Partition

/-!
# Volume atlases from the coordinate formula for a measure

If the local density of μ is r against ν, the inverse density J = 1/r
takes the restricted measure μ to ν in coordinates. This single equality
of measures gives the change of variables for compactly supported tests.
No separate assumptions on their integrability are needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open MeasureTheory Set Filter
open scoped Manifold ContDiff

variable {S E : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure S) (ν : Measure E) [IsLocallyFiniteMeasure ν]

namespace DensityChart

/-- A coordinate Jacobian, only specified inside the chart. -/
structure InverseDensity (c : OpenPartialHomeomorph S E) where
  J : S → ℝ
  positive : ∀ s ∈ c.source, 0 < J s
  regular : ContinuousOn J c.source
  pushforward : Measure.map c ((μ.restrict c.source).withDensity
    (fun s => ENNReal.ofReal (J s))) = ν.restrict c.target

variable {μ ν} {c : OpenPartialHomeomorph S E} (j : InverseDensity μ ν c)

omit [NormedSpace ℝ E] in
/-- Convert the measure identity to the integration formula in a volume atlas. -/
theorem InverseDensity.changeOfVariables (f : E → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ c.target) :
    Integrable (fun s => c.source.indicator j.J s * f (c s)) μ ∧
    (∫ s, c.source.indicator j.J s * f (c s) ∂μ) = ∫ x, f x ∂ν := by
  let m := μ.restrict c.source
  let D := m.withDensity (fun s => ENNReal.ofReal (j.J s))
  have hs := c.open_source.measurableSet
  have hj := (j.regular.aemeasurable (μ := μ) hs).real_toNNReal
  have hp : AEMeasurable c D :=
    (c.continuousOn.aemeasurable (μ := μ) hs).mono_ac (withDensity_absolutelyContinuous _ _)
  have hi : Integrable f (Measure.map c D) := by
    rw [show Measure.map c D = ν.restrict c.target from j.pushforward]
    exact (hf.integrable_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hi' := (integrable_map_measure hi.aestronglyMeasurable hp).mp hi
  have hjf : (fun s => (j.J s).toNNReal • (f ∘ c) s) =ᵐ[m] (fun s => j.J s * f (c s)) := by
    filter_upwards [ae_restrict_mem (μ := μ) hs] with s hs'
    change ((j.J s).toNNReal : ℝ) * f (c s) = _
    rw [Real.coe_toNNReal _ (j.positive _ hs').le]
  have hi'' : IntegrableOn (fun s => j.J s * f (c s)) c.source μ :=
    ((integrable_withDensity_iff_integrable_smul₀ hj).mp hi').congr hjf
  have hind : (fun s => c.source.indicator j.J s * f (c s)) =
      c.source.indicator (fun s => j.J s * f (c s)) :=
    funext fun _ => (indicator_mul_left c.source j.J (f ∘ c)).symm
  rw [hind]
  refine ⟨hi''.integrable_indicator hs, ?_⟩
  rw [integral_indicator hs, ← integral_congr_ae hjf, ← integral_withDensity_eq_integral_smul₀ hj]
  change (∫ s, f (c s) ∂D) = _
  rw [← integral_map hp hi.aestronglyMeasurable,
    show Measure.map c D = ν.restrict c.target from j.pushforward]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (Function.support_subset_iff'.mp (subset_trans subset_closure ht))

def InverseDensity.toDensityChart : DensityChart μ ν where
  chart := c
  jac := c.source.indicator j.J
  outside _ hs := indicator_of_notMem hs _
  positive s hs := by rw [indicator_of_mem hs]; exact j.positive s hs
  transfer := j.changeOfVariables

end DensityChart

variable [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]

/-- Starting from the canonical charts, only their coordinate Jacobians
are required to obtain the volume cover. -/
def VolumeCover.fromJacobians
    (J : ∀ x : S, DensityChart.InverseDensity μ ν (chartAt E x)) : VolumeCover μ ν S :=
  VolumeCover.ofChartAt (fun x => (J x).toDensityChart) (fun _ => rfl)

/-- A finite volume atlas, with all partition and cutoff data constructed
from the compact manifold and the coordinate formula for its measure. -/
def VolumeAtlas.fromJacobians [CompactSpace S] [T2Space S] [FiniteDimensional ℝ E]
    (J : ∀ x : S, DensityChart.InverseDensity μ ν (chartAt E x)) : VolumeAtlas μ ν :=
  (VolumeCover.fromJacobians μ ν J).toVolumeAtlas

end NonlinearBKNMorphism.Bochner
