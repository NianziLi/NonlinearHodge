import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatDensityDescent

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open Parabolic CompactRealFormMetricDescent
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
variable {D E Y F S Γ : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [Group Γ] [MulAction Γ D]

/-- A classical solution on positive times with just continuous initial trace.
The densities are nonnegative on the base and are prescribed by the
equation only for positive times strictly below T. -/
def LocalEvolution (π : D → S) (L : Γ → Y → Y) (g : D → Bil E)
    (m : Y → Bil F) (U₀ : D → Y) (T : ℝ) : Prop :=
  ∃ (U : D × ℝ → Y) (e q : S × ℝ → ℝ),
    MetricHeatFlowOn g m U (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) (Ioo 0 T) ∧
    (∀ (γ : Γ) d t, t ∈ Ioo 0 T → U (γ • d,t) = L γ (U (d,t))) ∧
    (∀ z, 0 ≤ e z) ∧ (∀ z, 0 ≤ q z) ∧
    ContinuousOn (fun z : D × ℝ => if z.2 = 0 then U₀ z.1 else U z) (univ ×ˢ Ico 0 T)

theorem LocalEvolution.continuous_initial {π : D → S} {L : Γ → Y → Y}
    {g : D → Bil E} {m : Y → Bil F} {f : D → Y} {T : ℝ}
    (h : LocalEvolution π L g m f T) (hT : 0 < T) : Continuous f := by
  obtain ⟨u,e,q,_,_,_,_,hc⟩ := h
  have h₁ : Continuous (fun x : D => (x,(0:ℝ))) := continuous_id.prodMk continuous_const
  have h₂ := hc.comp_continuous h₁ (fun x => ⟨mem_univ x,le_rfl,hT⟩)
  simpa [Function.comp_def] using h₂

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
