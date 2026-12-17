import ComplexFiberBundle.Geometry.HodgeVariation.KodairaSpencerCoordinates
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
open MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {ι : Type*}

/-- Compactness converts a local product filter bound to a bound
uniform on the chosen compact core of a chart. -/
theorem tube {S : Type*} [TopologicalSpace S] {p : Filter ι}
    {K : Set S} (hk : IsCompact K) {Q : ι → S → Prop}
    (h : ∀ s ∈ K, ∀ᶠ z in p ×ˢ 𝓝 s, Q z.1 z.2) : ∀ᶠ n in p, ∀ s ∈ K, Q n s := by
  refine hk.induction_on (p := fun T => ∀ᶠ n in p, ∀ s ∈ T, Q n s)
    (by simp) (fun _ _ h₁ h₂ => h₂.mono fun _ hv _ ht => hv _ (h₁ ht))
    (fun _ _ h₁ h₂ => (h₁.and h₂).mono fun _ hv _ ht =>
      ht.elim (hv.1 _) (hv.2 _)) ?_
  intro s hs
  obtain ⟨U,hU,W,hW,h₁⟩ := mem_prod_iff.mp (h s hs)
  exact ⟨W,mem_nhdsWithin_of_mem_nhds hW,mem_of_superset hU
    (fun _ hu _ hw => h₁ (Set.mk_mem_prod hu hw))⟩

theorem ball_limit {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    {p : Ultrafilter ι} {f : ι → V} (h : ∀ᶠ i in (p : Filter ι), ‖f i‖ ≤ 1) :
    ∃ l, Tendsto f (p : Filter ι) (𝓝 l) := by
  have h₁ : (↑(p.map f) : Filter V) ≤ 𝓟 (Metric.closedBall 0 1) :=
    le_principal_iff.mpr (show ∀ᶠ i in (p : Filter ι), f i ∈ Metric.closedBall 0 1 by
      simpa only [Metric.mem_closedBall,dist_zero_right] using h)
  obtain ⟨l,_,hl⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ h₁
  exact ⟨l,hl⟩

open Metric in
private theorem disk_estimate {u : ℂ → ℂ} {x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : ∀ t ∈ ball x (2*r), AnalyticAt ℂ u t ∧ ‖u t‖ ≤ 1) (hy : y ∈ ball x r) :
    dist (u y) (u x) ≤ 1/r * dist y x := by
  have hd : DifferentiableOn ℂ u (ball x (2*r)) :=
    fun t ht => (hu t ht).1.differentiableAt.differentiableWithinAt
  have hb (a : ℂ) (ha : a ∈ ball x r) : ‖deriv u a‖ ≤ 1/r := by
    have hs : closedBall a r ⊆ ball x (2*r) :=
      closedBall_subset_ball' (by linarith only [mem_ball.mp ha])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hd.diffContOnCl_ball hs) (fun t ht => (hu t (hs (sphere_subset_closedBall ht))).2)
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun a ha => (hu a (ball_subset_ball (by linarith only [hr] : r ≤ 2*r) ha)).1.differentiableAt)
    hb (mem_ball_self hr) hy

open Metric in
theorem scalar_limit {p : Ultrafilter ι} {H : ι → ℂ → ℂ} {x : ℂ}
    (h : ∀ᶠ z in (p : Filter ι) ×ˢ 𝓝 x, AnalyticAt ℂ (H z.1) z.2 ∧ ‖H z.1 z.2‖ ≤ 1) :
    ∃ l, Tendsto (fun z => H z.1 z.2) ((p : Filter ι) ×ˢ 𝓝 x) (𝓝 l) := by
  obtain ⟨U,hU,W,hW,h₁⟩ := mem_prod_iff.mp h
  obtain ⟨R,hR,h₂⟩ := Metric.mem_nhds_iff.mp hW
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hb : ∀ᶠ i in (p : Filter ι), ∀ t ∈ ball x (2*r),
      AnalyticAt ℂ (H i) t ∧ ‖H i t‖ ≤ 1 := by
    rw [show 2*r = R by unfold r; ring]
    exact mem_of_superset hU (fun _ hi _ ht => h₁ (Set.mk_mem_prod hi (h₂ ht)))
  obtain ⟨l,hl⟩ := ball_limit (f := fun i => H i x) (hb.mono fun _ hi =>
    (hi x (mem_ball_self (by positivity))).2)
  have h₃ : Tendsto (fun z : ι × ℂ => 1/r * dist z.2 x + dist (H z.1 x) l)
      ((p : Filter ι) ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_def,dist_self,mul_zero,add_zero] using
      ((tendsto_const_nhds (x := 1/r)).mul ((tendsto_snd (g := 𝓝 x)).dist (tendsto_const_nhds (x := x)))).add
        ((hl.comp tendsto_fst).dist (tendsto_const_nhds (x := l)))
  refine ⟨l,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [tendsto_fst.eventually hb,tendsto_snd (ball_mem_nhds x hr),
    h₃ (gt_mem_nhds hε)] with z hz hz' hε'
  exact (dist_triangle _ (H z.1 x) _).trans_lt
    ((add_le_add_left (disk_estimate hr hz hz') _).trans_lt hε')

theorem analytic_of_joint {p : Filter ι} [p.NeBot] {H : ι → ℂ → ℂ} {f : ℂ → ℂ} {x : ℂ}
    (h : ∀ᶠ z in p ×ˢ 𝓝 x, AnalyticAt ℂ (H z.1) z.2)
    (hc : ∀ᶠ y in 𝓝 x, Tendsto (fun z => H z.1 z.2) (p ×ˢ 𝓝 y) (𝓝 (f y))) :
    AnalyticAt ℂ f x := by
  obtain ⟨U,hU,W,hW,h₁⟩ := mem_prod_iff.mp h
  let B := interior (W ∩ {y | Tendsto (fun z => H z.1 z.2) (p ×ˢ 𝓝 y) (𝓝 (f y))})
  have hB : B ∈ 𝓝 x := interior_mem_nhds.mpr (inter_mem hW hc)
  have hl (y : ℂ) (hy : y ∈ B) :
      Tendsto (fun z => H z.1 z.2) (p ×ˢ 𝓝 y) (𝓝 (f y)) := (interior_subset hy).2
  have hu : TendstoLocallyUniformlyOn H f p B := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε y hy
    have hr : 0 < ε/3 := by positivity
    obtain ⟨D,hD,T,hT,he⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp (hl y hy) (ε/3) hr)
    refine ⟨T ∩ B,inter_mem (mem_nhdsWithin_of_mem_nhds hT) self_mem_nhdsWithin,?_⟩
    filter_upwards [hD] with i hi
    rintro z ⟨hz,hz'⟩
    have hd : ∀ᶠ j in p, dist (H j z) (f y) < ε/3 :=
      mem_of_superset hD (fun _ hj => he (Set.mk_mem_prod hj hz))
    have hs : Tendsto (fun j => H j z) p (𝓝 (f z)) :=
      (hl z hz').comp (tendsto_id.prodMk tendsto_const_nhds)
    have hb := le_of_tendsto (hs.dist (tendsto_const_nhds (x := f y)))
      (hd.mono fun _ hh => hh.le)
    have ha : dist (H i z) (f y) < ε/3 := he (Set.mk_mem_prod hi hz)
    rw [dist_comm] at ha
    exact (dist_triangle _ (f y) _).trans_lt (by linarith only [ha,hb,hε])
  have hd : ∀ᶠ i in p, DifferentiableOn ℂ (H i) B := by
    filter_upwards [hU] with i hi
    intro z hz
    have hz' : AnalyticAt ℂ (H i) z := h₁ (Set.mk_mem_prod hi (interior_subset hz).1)
    exact hz'.differentiableAt.differentiableWithinAt
  exact (hu.differentiableOn hd isOpen_interior).analyticAt hB

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
end
