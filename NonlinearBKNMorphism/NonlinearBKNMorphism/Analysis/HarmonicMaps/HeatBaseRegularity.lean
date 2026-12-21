import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatEnergyVariation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedSourceMetric

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow.Parabolic CompactRealFormMetricDescent

universe u
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

/-- Pull back a smooth coordinate expression and its time derivative along
a continuous spatial chart. The spatial argument stays fixed on each time line. -/
private lemma timeRegularInCoordinates {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X × ℝ → ℝ) (F : E × ℝ → ℝ) (p : X × ℝ) (b : X → E)
    (hb : ContinuousAt b p.1)
    (he : ∀ᶠ x in 𝓝 p.1, ∀ t, f (x,t) = F (b x,t))
    {U : Set (E × ℝ)} (ho : IsOpen U) (hp : (b p.1,p.2) ∈ U)
    (hF : ∀ w ∈ U, ContDiffAt ℝ ∞ F w) :
    ContinuousAt f p ∧
      ContinuousAt (fun w : X × ℝ => deriv (fun s => f (w.1,s)) w.2) p ∧
      DifferentiableAt ℝ (fun s => f (p.1,s)) p.2 := by
  let B : X × ℝ → E × ℝ := fun w => (b w.1,w.2)
  have hc : ContinuousAt B p :=
    (hb.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  have hline (w : E × ℝ) (hw : w ∈ U) :
      HasDerivAt (fun s => F (w.1,s)) (fderiv ℝ F w (0,1)) w.2 := by
    have hi : HasDerivAt (fun s : ℝ => (w.1,s)) (0,1) w.2 :=
      (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' _)
    exact ((hF w hw).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt w.2 hi
  have hnear := (continuousAt_fst (p := p)).tendsto.eventually he
  have h0 : ContDiffAt ℝ ∞ F (B p) := hF _ hp
  refine ⟨?_,?_,?_⟩
  · apply (h0.continuousAt.comp hc).congr
    filter_upwards [hnear] with w hw
    exact (hw w.2).symm
  · have hd : ContinuousAt (fun w => fderiv ℝ F w (0,1)) (B p) :=
      (h0.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    apply (hd.comp hc).congr
    filter_upwards [hnear,hc.tendsto (ho.mem_nhds hp)] with w hw hw'
    change fderiv ℝ F (B w) (0,1) = deriv (fun s => f (w.1,s)) w.2
    rw [funext hw]
    exact (hline (B w) hw').deriv.symm
  · rw [funext he.self_of_nhds]
    exact (hline (B p) hp).differentiableAt

variable {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

local instance : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model

/-- Spatial energy and squared speed descend continuously from the covering.
The time derivative of the energy also descends continuously. -/
theorem heatBaseRegularity (hπ : IsCoveringMap π) (honto : Function.Surjective π)
    {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]
    {g : D → Bil S.model} {h : Y → Bil F} {u : D × ℝ → Y}
    {e q : S.carrier × ℝ → ℝ} :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    ∀ (_hg : IsSmoothRiemannianMetric S.model g) (_hh : IsSmoothRiemannianMetric F h)
      (_H : MetricHeatFlow g h u (fun p => e (π p.1,p.2)) (fun p => q (π p.1,p.2))),
    ContinuousOn e (univ ×ˢ Ioo (-1:ℝ) 1) ∧ ContinuousOn q (univ ×ˢ Ioo (-1:ℝ) 1) ∧
    ContinuousOn (fun p : S.carrier × ℝ => deriv (fun s => e (p.1,s)) p.2)
      (univ ×ˢ Ioo (-1:ℝ) 1) ∧
    ∀ x t, t ∈ Ioo (-1:ℝ) 1 → DifferentiableAt ℝ (fun s => e (x,s)) t := by
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  intro hg hh H
  have atPoint (p : S.carrier × ℝ) (ht : p.2 ∈ Ioo (-1:ℝ) 1) :
      ContinuousAt e p ∧ ContinuousAt q p ∧
      ContinuousAt (fun w : S.carrier × ℝ => deriv (fun s => e (w.1,s)) w.2) p ∧
      DifferentiableAt ℝ (fun s => e (p.1,s)) p.2 := by
    obtain ⟨d,hd⟩ := honto p.1
    let b := chartAt S.model (π d)
    let c := chartAt S.model d
    have hx : p.1 ∈ b.source := hd ▸ mem_chart_source S.model (π d)
    have hz : b p.1 ∈ c.target := by
      rw [← hd,← chart_eq (S := S) hπ d d]
      exact c.map_source (mem_chart_source _ _)
    have hb := b.continuousAt hx
    let P := fun w : S.model × ℝ => (π (c.symm w.1),w.2)
    let U := c.target ×ˢ Ioo (-1:ℝ) 1
    have ho : IsOpen U := c.open_target.prod isOpen_Ioo
    have hp : (b p.1,p.2) ∈ U := ⟨hz,ht⟩
    have he (f : S.carrier × ℝ → ℝ) : ∀ᶠ x in 𝓝 p.1, ∀ t, f (x,t) = (f ∘ P) (b x,t) := by
      filter_upwards [b.open_source.mem_nhds hx,hb.tendsto (c.open_target.mem_nhds hz)] with x hx' hz'
      intro t
      change f (x,t) = f (π (c.symm (b x)),t)
      rw [chart_symm (S := S) hπ d hz',b.left_inv hx']
    have hr (w : S.model × ℝ) (hw : w ∈ U) :
        ContDiffAt ℝ ∞ (e ∘ P) w ∧ ContDiffAt ℝ ∞ (q ∘ P) w := by
      have ha := H.energyRegular hg hh d (u (c.symm w.1,w.2)) (p := w) hw
        (mem_chart_source _ _)
      exact ⟨ha.1,ha.2.1⟩
    have re := timeRegularInCoordinates e (e ∘ P) p b hb (he e) ho hp (fun w hw => (hr w hw).1)
    have rq := timeRegularInCoordinates q (q ∘ P) p b hb (he q) ho hp (fun w hw => (hr w hw).2)
    exact ⟨re.1,rq.1,re.2⟩
  exact ⟨fun p hp => (atPoint p hp.2).1.continuousWithinAt,
    fun p hp => (atPoint p hp.2).2.1.continuousWithinAt,
    fun p hp => (atPoint p hp.2).2.2.1.continuousWithinAt,
    fun x t ht => (atPoint (x,t) ht).2.2.2⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
