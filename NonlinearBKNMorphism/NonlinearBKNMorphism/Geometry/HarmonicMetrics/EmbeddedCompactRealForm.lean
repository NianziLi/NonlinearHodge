import NonlinearBKNMorphism.Geometry.HarmonicMetrics.CompactCurveVelocities
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticFiberStabilizer

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.AnalyticPresentation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

local notation "E" => (Slot R.n → ℂ)


def embeddedSlope : p.G.model →L[ℂ] E :=
  fderiv ℂ (fun v => R.coord (p.e.symm ((chartAt p.G.model (1 : p.G.carrier)).symm v))) ((chartAt p.G.model (1 : p.G.carrier)) 1)

theorem slope_derivative :
    HasFDerivAt (fun v => R.coord (p.e.symm ((chartAt p.G.model (1 : p.G.carrier)).symm v))) p.embeddedSlope ((chartAt p.G.model (1 : p.G.carrier)) 1) := by
  apply DifferentiableAt.hasFDerivAt
  apply mdifferentiableAt_iff_differentiableAt.mp
  exact ((p.analytic.mdifferentiable (by simp)) ((chartAt p.G.model (1 : p.G.carrier)).symm ((chartAt p.G.model (1 : p.G.carrier)) 1))).comp ((chartAt p.G.model (1 : p.G.carrier)) 1)
    ((mdifferentiable_chart (I := 𝓘(ℂ,p.G.model)) (1 : p.G.carrier)).mdifferentiableAt_symm
      ((chartAt p.G.model (1 : p.G.carrier)).map_source (mem_chart_source _ _)))

theorem project_slope (v : p.G.model) : p.P (p.embeddedSlope v) = v := by
  have hf := p.P.hasFDerivAt.comp ((chartAt p.G.model (1 : p.G.carrier)) 1) (p.slope_derivative.sub_const (R.coord 1))
  have he : p.P ∘ (fun x => R.coord (p.e.symm ((chartAt p.G.model (1 : p.G.carrier)).symm x)) - R.coord 1) =ᶠ[𝓝 ((chartAt p.G.model (1 : p.G.carrier)) 1)]
      id := by
    filter_upwards [(chartAt p.G.model (1 : p.G.carrier)).open_target.eventually_mem ((chartAt p.G.model (1 : p.G.carrier)).map_source (mem_chart_source _ _))] with x hx
    have h := p.chart 1 ((chartAt p.G.model (1 : p.G.carrier)).symm x)
    rw [inv_one,one_mul] at h
    exact h.symm.trans ((chartAt p.G.model (1 : p.G.carrier)).right_inv hx)
  exact DFunLike.congr_fun (hf.unique
    ((hasFDerivAt_id (𝕜 := ℂ) ((chartAt p.G.model (1 : p.G.carrier)) 1)).congr_of_eventuallyEq he)) v

theorem full_tangent (v : p.G.model) : R.Tangent univ (p.embeddedSlope v) := by
  obtain ⟨a,h₀,_,_,hv⟩ := CompactFormComparison.shortCurve
    ((chartAt p.G.model (1 : p.G.carrier)).open_target.mem_nhds ((chartAt p.G.model (1 : p.G.carrier)).map_source (mem_chart_source _ _))) v
  refine ⟨fun t => p.e.symm ((chartAt p.G.model (1 : p.G.carrier)).symm (a t)),?_,fun _ => mem_univ _,?_⟩
  · dsimp only
    rw [h₀,(chartAt p.G.model (1 : p.G.carrier)).left_inv (mem_chart_source _ _), map_one]
  · have hd := p.slope_derivative.restrictScalars ℝ
    rw [← h₀] at hd
    exact hd.comp_hasDerivAt 0 hv

theorem curve_tangent {K : Subgroup p.G.carrier} {U : Set R.Points}
    (hk : ∀ g : p.G.carrier, g ∈ K ↔ p.e.symm g ∈ U)
    {v : p.G.model} (hv : subgroupVelocity p.G K v) : R.Tangent U (p.embeddedSlope v) := by
  obtain ⟨c,h₀,hK,hc,hv⟩ := hv
  refine ⟨fun t => p.e.symm (c t),by simp [h₀],fun t => (hk _).mp (hK t),?_⟩
  have hd := p.slope_derivative.restrictScalars ℝ
  rw [← show chartAt p.G.model (1 : p.G.carrier) (c 0) = chartAt p.G.model (1 : p.G.carrier) 1 by rw [h₀]] at hd
  refine (hd.comp_hasDerivAt 0 hv).congr_of_eventuallyEq ?_
  have hm : c 0 ∈ (chartAt p.G.model (1 : p.G.carrier)).source := by rw [h₀];exact mem_chart_source _ _
  filter_upwards [hc.continuous.continuousAt.eventually ((chartAt p.G.model (1 : p.G.carrier)).open_source.eventually_mem hm)] with t ht
  change R.coord (p.e.symm (c t)) = R.coord (p.e.symm ((chartAt p.G.model (1 : p.G.carrier)).symm ((chartAt p.G.model (1 : p.G.carrier)) (c t))))
  rw [(chartAt p.G.model (1 : p.G.carrier)).left_inv ht]

theorem compactRealFormVelocity {K : Subgroup p.G.carrier} {U : Set R.Points}
    (hk : ∀ g : p.G.carrier, g ∈ K ↔ p.e.symm g ∈ U)
    (h : R.CompactRealForm U) : CompactRealFormVelocity p.G K := by
  have hc : IsCompact (K : Set p.G.carrier) := by
    apply p.embedding.isCompact_iff.mpr
    have he : (fun g => R.coord (p.e.symm g)) '' (K : Set p.G.carrier) = R.coord '' U := by
      ext z
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact ⟨p.e.symm g,(hk _).mp hg,rfl⟩
      · rintro ⟨g,hg,rfl⟩
        refine ⟨p.e g,(hk _).mpr ?_,?_⟩
        · rwa [p.e.symm_apply_apply]
        · exact congrArg R.coord (p.e.symm_apply_apply g)
    rw [he]
    exact h.1
  obtain ⟨L,hl,hs⟩ := velocitySubspace p.G K hc
  have hp (w : E) (hw : R.Tangent U w) : p.P w ∈ L := by
    obtain ⟨c,h₀,hc,hd⟩ := hw
    let a := fun t => p.e (c t)
    have ha : a 0 = 1 := by simp [a,h₀]
    have hm (t : ℝ) : p.e.symm (a t) = c t := p.e.symm_apply_apply _
    have ht : ContinuousAt a 0 := by
      apply (p.embedding.continuousAt_iff).mpr
      simpa only [Function.comp_def,hm] using hd.continuousAt
    refine hs a ha ht (fun t => (hk _).mpr (by rw [hm];exact hc t)) _ ?_
    have hd' := (p.P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hd.sub_const (R.coord 1))
    refine hd'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change (chartAt p.G.model (1 : p.G.carrier)) (a t) = p.P (R.coord (c t) - R.coord 1)
    rw [p.chart,inv_one,one_mul,hm]
  refine ⟨hc,fun v => ?_⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := (h.2.1 _).mp (p.full_tangent v)
  have h₁ := hp x hx
  have h₂ := hp y hy
  have hv : v = p.P x + Complex.I • p.P y := by
    simpa only [p.project_slope,map_add,map_smul] using congrArg p.P hxy
  refine ⟨(p.P x,p.P y),⟨(hl _).mp h₁,(hl _).mp h₂,hv⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,he⟩
  change v = a + Complex.I • b at he
  have he' : a - p.P x = Complex.I • (p.P y - b) := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr ((he.symm.trans hv).trans (add_comm _ _))
  have hx' := p.curve_tangent hk ((hl _).mp (L.sub_mem ((hl _).mpr ha) h₁))
  have hy' := p.curve_tangent hk ((hl _).mp (L.sub_mem h₂ ((hl _).mpr hb)))
  rw [he',map_smul] at hx'
  have hb' : p.P y - b = 0 := by
    simpa only [p.project_slope,map_zero] using congrArg p.P (h.2.2 _ hy' hx')
  rw [hb',smul_zero] at he'
  exact Prod.ext (sub_eq_zero.mp he') (sub_eq_zero.mp hb').symm

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.AnalyticPresentation
end
