import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMetricFlow
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSliceNorms

/-!
# Metric heat estimates in fixed source volume charts

The heat equation is stated on the given manifolds. In the conclusion
we use the derivative and the trace of the Hessian of the spatial map.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h : Y → Bil F}
    [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X]
    [MeasurableSpace E] [BorelSpace E] {σ : Measure X}

/-- The intrinsic estimate for heat flow between two manifolds.
The first argument of each supremum ranges over the original compact
set. The squared densities are tied to the two metrics pointwise. -/
def HasHeatSliceEstimates (σ : Measure X)
    (hg : IsSmoothRiemannianMetric E g) (h : Y → Bil F) : Prop :=
  ∀ (w : ℕ → X × ℝ → Y) (e q : ℕ → X × ℝ → ℝ),
    (∀ j, MetricHeatFlow g h (w j) (e j) (q j)) →
    (∀ W : Set X, IsOpen W → IsCompact (closure W) → ∀ j,
      IntegrableOn (e j) (W ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) ∧
      IntegrableOn (q j) (W ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume)) →
    (∀ W : Set X, IsOpen W → IsCompact (closure W) →
      ∃ C : ℝ, ∀ j, localIntegral σ W (e j) ≤ C) →
    (∀ W : Set X, IsOpen W → IsCompact (closure W) →
      Tendsto (fun j => localIntegral σ W (q j)) atTop (𝓝 0)) →
    ∀ A : Set X, A.Nonempty → IsCompact A →
    let n := fun (j : ℕ) (x : X) => metricSliceNorms hg h (fun y => w j (y,0)) x
    (∃ C : ℝ, ∀ j x, x ∈ A → (n j x).1 ≤ C) ∧
    (∀ j, BddAbove (Set.range fun x : A => (n j x).2)) ∧
    BddAbove (Set.range fun j => ⨆ x : A, (n j x).1) ∧
      Tendsto (fun j => ⨆ x : A, (n j x).2) atTop (𝓝 0)

/-- Apply the local Bochner and mean value estimates to the coordinate
representatives of a smooth solution. -/
theorem heatSlices_of_volumeCharts
    (hg : IsSmoothRiemannianMetric E g) (hn : Hadamard.NPC h)
    (A : ∀ x : X, VolumeChart X E (Fin (Module.finrank ℝ E)) σ x)
    (hc : ∀ x, (A x).c = chartAt E x)
    (hm : ∀ x, (A x).S.g = metricInChart g x)
    (hΓ : ∀ x, (A x).S.Γ = metricChristoffel (metricInChart g x)) :
    HasHeatSliceEstimates σ hg h := by
  intro w e q hw hint hbd hdis K hne hK n
  let H := metricHeatSequence A (targetOfNPC hn) hw hc hm hΓ
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have he : n = H.norms := by
    funext j x
    exact metricSliceNorms_eq hg hn A H hc hm hΓ j x
  rw [he]
  exact coordinateSliceEstimates H hint hbd hdis K hne hK

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
