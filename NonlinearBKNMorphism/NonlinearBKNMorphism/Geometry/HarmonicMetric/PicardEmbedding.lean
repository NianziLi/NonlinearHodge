import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardFiber
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveParams

/-!
# The unitary ruling as a holomorphically embedded fibre

At a fixed parameter the inverse gauge followed by projectivization
defines the inclusion. In a projective chart one can forget the first
coordinate and use the forward gauge at the fixed parameter. This gives
a holomorphic left inverse near each point of the fibre.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Complex Set Filter Topology Examples Twisted.Dual
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

local notation "J" => 𝓘(ℂ,ℂ)
local notation "V" => (ℂ × ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "J₂" => 𝓘(ℂ,Coord 2)
local notation "K" => 𝓘(ℂ,M)
local notation "P" => (ModelWithCorners.prod J J)
local notation "W" => (ModelWithCorners.prod P 𝓘(ℂ,V))

set_option maxHeartbeats 950000

private theorem col_eq_rep (b : Bool) (w : ℂ) : col b w = Twisted.Dual.rep b w := by
  cases b <;> rfl

theorem unitary_param (u : ℂ) (b : Bool) (x : Coord 2) :
    point u (x 0) (col b (x 1)) = Twisted.param u b x := by
  rw [col_eq_rep,point_rep]

theorem unitary_point_hol (u z : ℂ) {v : V} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℂ,ℂ × V) J₂ ∞ (fun p : ℂ × V => point u p.1 p.2) (z,v) := by
  obtain ⟨b,hb⟩ := Twisted.coord_cover (ray v)
  have hd := (ray_mem b hv).mp hb
  let f := fun p : ℂ × V => ![p.1,den (!b) p.2 / den b p.2]
  have hD (c : Bool) : ContDiffAt ℂ ∞ (fun p : ℂ × V => den c p.2) (z,v) := by
    cases c
    · exact contDiffAt_snd.snd
    · exact contDiffAt_snd.fst
  have hf : ContDiffAt ℂ ∞ f (z,v) := by
    apply contDiffAt_pi.mpr
    intro k
    fin_cases k
    · exact contDiffAt_fst
    · exact (hD (!b)).div (hD b) hd
  apply ((Twisted.param_smooth u b _).comp (z,v) hf.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [(hD b).continuousAt.eventually_ne hd,
    continuousAt_snd.eventually (eventually_ne_nhds hv)] with p hp hp'
  have he : ray (col b (f p 1)) = ray p.2 := by
    rw [ray_col]
    change (Twisted.coord b).symm (den (!b) p.2 / den b p.2) = _
    rw [← ray_coord,(Twisted.coord b).left_inv ((ray_mem b hp').mpr hp)]
  obtain ⟨t,ht,e⟩ := (ray_eq (col_ne b (f p 1)) hp').mp he
  change point u p.1 p.2 = Twisted.param u b (f p)
  rw [← unitary_param,e,point_scale _ _ _ ht]
  rfl

private theorem col_diff (b : Bool) : ContDiff ℂ ∞ (col b) := by
  cases b
  · exact contDiff_id.prodMk contDiff_const
  · exact contDiff_const.prodMk contDiff_id

private theorem composed_col {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : ℂ → (V ≃ₗ[ℂ] V)) (h : ContDiff ℂ ∞ (fun q : ℂ × V => L q.1 q.2))
    (b : Bool) {a w : E → ℂ} {x : E} (ha : ContDiffAt ℂ ∞ a x) (hw : ContDiffAt ℂ ∞ w x) :
    ContDiffAt ℂ ∞ (fun y => L (a y) (col b (w y))) x := by
  let f := fun y => (a y,col b (w y))
  have hf : ContDiffAt ℂ ∞ f x := ha.prodMk ((col_diff b).contDiffAt.comp x hw)
  exact h.contDiffAt.comp x hf

namespace Branch

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
  [IsManifold J ∞ S] (B : Branch S) (i s : S) (hi : s ∈ B.U i) (u : ℂ)

theorem fiber_param_hol (hu : u = B.multiplier i s) (b : Bool) :
    ContMDiff J₂ K ∞ (B.fiber i s hi u ∘ Twisted.param u b) := by
  intro x
  let v := fun y : Coord 2 => (B.unitary i s hi u (y 0)).symm (col b (y 1))
  have hn : v x ≠ 0 := (B.unitary i s hi u (x 0)).symm.map_ne_zero_iff.mpr (col_ne b _)
  have hh : ∀ k : Fin 2, ContDiffAt ℂ ∞ (fun y : Coord 2 => y k) x :=
    contDiffAt_pi.mp contDiffAt_id
  have hv : ContDiffAt ℂ ∞ v x :=
    composed_col (fun z => (B.unitary i s hi u z).symm)
      (B.hol_frame_inv i s hi u) b (hh 0) (hh 1)
  have hf : ContMDiffAt J₂ P ∞ (fun y : Coord 2 => (s,y 0)) x :=
    contMDiffAt_const.prodMk (hh 0).contMDiffAt
  have hg : ContMDiffAt J₂ W ∞ (fun y : Coord 2 => ((s,y 0),v y)) x :=
    hf.prodMk hv.contMDiffAt
  let g := fun p : (S × ℂ) × V => B.atlas.project i p.1.1 p.1.2 p.2
  let f := fun y : Coord 2 => ((s,y 0),v y)
  have h : ContMDiffAt W K ∞ g (f x) := B.atlas.project_hol i s hi (x 0) hn
  have h' : ContMDiffAt J₂ K ∞ (g ∘ f) x := h.comp x hg
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards with y
  change B.fiber i s hi u (Twisted.param u b y) = B.atlas.project i s (y 0) (v y)
  rw [← unitary_param,B.fiber_raw i s hi u hu _ (col_ne b _)]

theorem fiber_hol (hu : u = B.multiplier i s) :
    ContMDiff J₂ K ∞ (B.fiber i s hi u) := by
  intro y
  obtain ⟨⟨b,a⟩,hy⟩ := Twisted.chart_cover u y
  have h := B.fiber_param_hol i s hi u hu b (Twisted.chart u b a y)
  apply (h.comp y (Twisted.chart_smooth u b a hy)).congr_of_eventuallyEq
  filter_upwards [(Twisted.chart u b a).open_source.eventually_mem hy] with t ht
  exact congrArg (B.fiber i s hi u) ((Twisted.chart u b a).left_inv ht).symm

/-- Recovery in a projective chart keeps the lift of the elliptic
coordinate and evaluates the gauge at the fixed parameter. -/
def recover (a : ℂ) (b : Bool) (p : B.atlas.Projective) : Twisted u :=
  let x := B.atlas.localChart i s a b p
  point u x.1.2 (B.unitary i s hi u x.1.2 (col b x.2))

theorem recover_hol (a : ℂ) (b : Bool) {p : B.atlas.Projective}
    (hp : p ∈ (B.atlas.localChart i s a b).source) :
    ContMDiffAt K J₂ ∞ (B.recover i s hi u a b) p := by
  let e := B.atlas.localChart i s a b
  let f := fun x : M => (x.1.2,B.unitary i s hi u x.1.2 (col b x.2))
  have he : ContMDiffAt K K ∞ e p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (B.atlas.chart_mem i s a b)) hp
  have hz : ContDiff ℂ ∞ (fun x : M => x.1.2) := contDiff_fst.snd
  have hf : ContDiffAt ℂ ∞ f (e p) :=
    hz.contDiffAt.prodMk (composed_col (B.unitary i s hi u)
      (B.hol_frame i s hi u) b hz.contDiffAt (show ContDiffAt ℂ ∞ Prod.snd (e p) from contDiffAt_snd))
  have hn : (f (e p)).2 ≠ 0 :=
    (B.unitary i s hi u (e p).1.2).map_ne_zero_iff.mpr (col_ne b _)
  let g := fun z : ℂ × V => point u z.1 z.2
  have hh : ContMDiffAt 𝓘(ℂ,ℂ × V) J₂ ∞ g ((f ∘ e) p) := unitary_point_hol u _ hn
  have hj : ContMDiffAt K 𝓘(ℂ,ℂ × V) ∞ (f ∘ e) p := hf.comp_contMDiffAt he
  change ContMDiffAt K J₂ ∞ (g ∘ f ∘ e) p
  exact hh.comp p hj

omit [IsManifold J ∞ S] in
theorem fiber_recover (hu : u = B.multiplier i s) (a : ℂ) (b : Bool)
    {p : B.atlas.Projective} (hp : p ∈ (B.atlas.localChart i s a b).source)
    (hs : (B.atlas.proj p).1 = s) :
    B.fiber i s hi u (B.recover i s hi u a b p) = p := by
  let e := B.atlas.localChart i s a b
  let x := e p
  have hm : B.atlas.project i ((chartAt ℂ s).symm x.1.1) x.1.2 (col b x.2) = p :=
    (B.atlas.chart_symm i s a b (e.map_source hp)).symm.trans (e.left_inv hp)
  have h : (chartAt ℂ s).symm x.1.1 = s :=
    (congrArg (fun q => (B.atlas.proj q).1) hm).trans hs
  rw [h] at hm
  exact (B.fiber_point i s hi u hu x.1.2 (col_ne b x.2)).trans hm

omit [IsManifold J ∞ S] in
theorem fiber_chart_cover (y : Twisted u) :
    ∃ a b, B.fiber i s hi u y ∈ (B.atlas.localChart i s a b).source := by
  let p := B.fiber i s hi u y
  have hs : (B.atlas.proj p).1 = s := congrArg Prod.fst (B.proj_fiber i s hi u y)
  obtain ⟨a,ha⟩ := Square.covering.surjective (B.atlas.proj p).2
  obtain ⟨b,hb⟩ := Twisted.coord_cover (B.atlas.product (i,a) p).2
  have ht : (B.atlas.proj p).2 ∈ (Square.chart a).source := ha ▸ projection_mem (center_mem a)
  have hp : p ∈ (B.atlas.localChart i s a b).source :=
    (B.atlas.chart_source _ _ _ _ _).mpr
      ⟨⟨hs.symm ▸ hi,ht⟩,⟨hs.symm ▸ mem_chart_source ℂ s,ht⟩,hb⟩
  exact ⟨a,b,hp⟩

theorem fiber_leftInverse (hu : u = B.multiplier i s) (y : Twisted u) :
    ∃ g : B.atlas.Projective → Twisted u, ContMDiffAt K J₂ ∞ g (B.fiber i s hi u y) ∧
      g ∘ B.fiber i s hi u =ᶠ[𝓝 y] id := by
  obtain ⟨a,b,hp⟩ := B.fiber_chart_cover i s hi u y
  refine ⟨B.recover i s hi u a b,B.recover_hol i s hi u a b hp,?_⟩
  filter_upwards [(B.fiber_hol i s hi u hu y).continuousAt.eventually
    ((B.atlas.localChart i s a b).open_source.eventually_mem hp)] with t ht'
  exact (B.fiber_bijective i s hi u hu).1
    (B.fiber_recover i s hi u hu a b ht' (congrArg Prod.fst (B.proj_fiber i s hi u t)))

theorem fiber_immersion (hu : u = B.multiplier i s) (y : Twisted u) :
    Function.Injective (mfderiv J₂ K (B.fiber i s hi u) y) := by
  obtain ⟨g,hg,he⟩ := B.fiber_leftInverse i s hi u hu y
  have hd := he.mfderiv_eq (I := J₂) (I' := J₂)
  rw [mfderiv_comp y (hg.mdifferentiableAt (by simp))
    ((B.fiber_hol i s hi u hu y).mdifferentiableAt (by simp)),mfderiv_id] at hd
  intro v w hv
  have h := congrArg (mfderiv K J₂ g (B.fiber i s hi u y)) hv
  exact ((DFunLike.congr_fun hd v).symm.trans h).trans (DFunLike.congr_fun hd w)

theorem fiber_closedEmbedding (hu : u = B.multiplier i s) :
    IsClosedEmbedding (B.fiber i s hi u) :=
  (B.fiber_hol i s hi u hu).continuous.isClosedEmbedding (B.fiber_bijective i s hi u hu).1

theorem fiber_embedding (hu : u = B.multiplier i s) :
    IsEmbedding (B.fiber i s hi u) :=
  (B.fiber_closedEmbedding i s hi u hu).isEmbedding

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
