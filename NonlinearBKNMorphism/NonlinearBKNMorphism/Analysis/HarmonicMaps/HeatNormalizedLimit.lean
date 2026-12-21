import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSliceCoordinates
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameTrace
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSmoothFrames

/-!
# Compactness and harmonicity after centering

Apply the interior compactness and regularity theorems in smooth
orthonormal frames for the actual metric on each chart. All bounds
are uniform over the source and target charts.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent LocalCompactness

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h : Y → Bil F}

private theorem chartFrames (hg : IsSmoothRiemannianMetric E g) (p : X) :
    ∃ A : MovingFrame E (Fin (Module.finrank ℝ E)) (chartAt E p).target,
      SmoothOrthonormal A ∧ A.conn = metricChristoffel (metricInChart g p) ∧
      ∀ z ∈ (chartAt E p).target, ∀ v w,
        frameInner A.co z v w = metricInChart g p z v w := by
  refine smoothFramesExist (chartAt E p).open_target (metricInChart g p) ?_
    ((sourceOfMetric hg p).hs) (fun _ hz => chart_positive hg.2.1 p hz)
  intro z hz
  have h := metricInChart_smooth hg p _ ((chartAt E p).map_target hz)
  rw [(chartAt E p).right_inv hz] at h
  exact h

variable {Γ G : Type*} [Group Γ] [Group G] [MulAction Γ X] [MulAction G Y]
    [ContinuousConstSMul G Y] [SecondCountableTopology X] [FirstCountableTopology Y]
    [T2Space Y] {u : ℕ → X × ℝ → Y} {e q : ℕ → X × ℝ → ℝ}

/-- Convergence, equivariance and the classical harmonic equation once the
images of compact sets have been confined to compact sets. -/
theorem compactNormalizedSlices
    (hg : IsSmoothRiemannianMetric E g) (hh : IsSmoothRiemannianMetric F h)
    (ρ : Γ →* G) (H : ∀ j, MetricHeatFlow g h (u j) (e j) (q j))
    (heq : ∀ j γ x, timeZero (u j) (γ • x) = ρ γ • timeZero (u j) x)
    (hc : ∀ A : Set X, A.Nonempty → IsCompact A →
      IsCompact (closure (⋃ j, timeZero (u j) '' A)))
    (hb : SliceControl e q) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : X → Y,
      (∀ p : X, C1Near (chartAt E p) (chartAt F (v p)) (chartAt E p p)
        (fun n => timeZero (u (s n))) v) ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ v ∧
      (∀ γ x, v (γ • x) = ρ γ • v x) ∧ ∀ p, metricTension hg h v p = 0 := by
  choose A hAs hAc hAm using chartFrames hg
  choose B hBs hBc hBm using chartFrames hh
  let w := fun n => timeZero (u n)
  have hsm := fun n => (H n).timeZero_smooth
  have hchart := fun n => slice_chart_smooth (hsm n)
  have hj (D : Set X) (hne : D.Nonempty) (hD : IsCompact D) :
      ∃ C : ℝ, ∀ (n : ℕ) (p : X) (r : Y) (z : E), z ∈ (chartAt E p).target →
        (chartAt E p).symm z ∈ D → w n ((chartAt E p).symm z) ∈ (chartAt F r).source →
        jetSize (A p) (B r) (chartRep (chartAt E p) (chartAt F r) (w n)) z ≤ C := by
    obtain ⟨C,hC⟩ := (hb D hne hD).1
    refine ⟨C,?_⟩
    intro n p r z hz hx hr
    let f := chartRep (chartAt E p) (chartAt F r) (w n)
    have hy : f z ∈ (chartAt F r).target := (chartAt F r).map_source hr
    have he := frame_orthonormal (A p) (hAm p) hz
    have hnorm := (H n).frame_values hg p r hz hr he
    rw [jetSize_frame_eq (A p) (B r) (hBm r) hz hy, hAc, hBc, hnorm]
    exact hC n _ hx
  obtain ⟨s,hs,v,hv,hlim⟩ := local_first_derivative_compactness A B w
    (fun n => (hsm n).continuous) hchart hc hj
  have hτ (D : Set X) (hne : D.Nonempty) (hD : IsCompact D) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ (p : X) (r : Y) (z : E), z ∈ (chartAt E p).target →
        (chartAt E p).symm z ∈ D → w (s n) ((chartAt E p).symm z) ∈ (chartAt F r).source →
        let f := chartRep (chartAt E p) (chartAt F r) (w (s n))
        let T := coordinateTension (A p) (B r) f z
        frameInner (B r).co (f z) T T ≤ ε ^ 2 := by
    filter_upwards [hs.tendsto_atTop.eventually ((hb D hne hD).2 ε hε)] with n hn
    intro p r z hz hx hr f T
    have hy : f z ∈ (chartAt F r).target := (chartAt F r).map_source hr
    have he := frame_orthonormal (A p) (hAm p) hz
    have hnorm := (H (s n)).frame_values hg p r hz hr he
    rw [hBm r _ hy]
    refine ((Real.sqrt_le_iff).mp ?_).2
    have hT : T = ∑ i, covHess (metricChristoffel (metricInChart g p))
        (metricChristoffel (metricInChart h r)) f z ((A p).vec z i) ((A p).vec z i) := by
      unfold T
      rw [tension_frame_eq (A p) (B r) hz hy, hAc, hBc]
    rw [hT]
    exact (congrArg Prod.snd hnorm).trans_le (hn _ hx)
  obtain ⟨hv',he,ht⟩ := smooth_equivariant_of_vanishing_tension ρ A B hAs hBs
    (fun j => w (s j)) v (fun j => hchart (s j)) (fun j => heq (s j)) hlim hτ
  refine ⟨s,hs,v,hlim,?_,he,?_⟩
  · intro p
    rw [contMDiffAt_iff]
    exact ⟨hv.continuousAt, (hv' p).contDiffWithinAt⟩
  · intro p
    let f := chartRep (chartAt E p) (chartAt F (v p)) v
    have hx := (chartAt E p).map_source (mem_chart_source E p)
    have hy : f (chartAt E p p) ∈ (chartAt F (v p)).target := by
      unfold f chartRep
      rw [(chartAt E p).left_inv (mem_chart_source E p)]
      exact (chartAt F (v p)).map_source (mem_chart_source F (v p))
    have hm := frame_orthonormal (A p) (hAm p) hx
    have hvan := ht p
    rw [tension_frame_eq (A p) (B (v p)) hx hy, hAc, hBc] at hvan
    have htr := hessian_trace_eq (metricChristoffel (metricInChart g p))
      (metricChristoffel (metricInChart h (v p))) f ((sourceOfMetric hg p).hs _ hx)
      (metricFrame_spec hg p) hm
    exact htr.trans hvan

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
