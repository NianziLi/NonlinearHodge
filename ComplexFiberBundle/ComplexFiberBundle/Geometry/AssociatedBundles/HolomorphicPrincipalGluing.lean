import ComplexFiberBundle.Geometry.AssociatedBundles.ProjectedPrincipalAtlas

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.ComplexGeometry.AssociatedBundle NzLean.ComplexGeometry.Theorem237

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields
namespace Reduction

variable {R S G Y : ComplexManifold.{0}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]
  (P : PrincipalGeometry R S G) (D : EffectiveGroup G Y)

/-! The total space of projected frames is a genuine analytic manifold.
Charts use the original frame over each point followed by an ordinary
product chart. All of the original bundle charts are biholomorphic. -/

abbrev ProdModel (S H : ComplexManifold.{0}) := S.model × H.model
abbrev Slice (S H : ComplexManifold.{0}) := S.carrier × H.carrier

abbrev prodCharts (S H : ComplexManifold.{0}) :
    ChartedSpace (ProdModel S H) (Slice S H) :=
  prodChartedSpace S.model S.carrier H.model H.carrier

theorem prodTop (S H : ComplexManifold.{0}) :
    let _ := prodCharts S H
    IsManifold 𝓘(ℂ, ProdModel S H) 1 (Slice S H) := by
  let _ := prodCharts S H
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (productI S H) 1 (S.carrier × H.carrier))

def coordTab (x : Total P D) :=
  chartAt (ModelProd S.model D.H.model) (tab P D x.1 x)
def patch (x : Total P D) :
    OpenPartialHomeomorph (Total P D) (ProdModel S D.H) :=
  (tab P D x.1).trans (coordTab P D x)

abbrev totalCharts : ChartedSpace (ProdModel S D.H) (Total P D) where
  atlas := Set.range (patch P D)
  chartAt := patch P D
  mem_chart_source x :=
    ⟨(baseCover P).center x.1, mem_chart_source (ModelProd S.model D.H.model) (tab P D x.1 x)⟩
  chart_mem_atlas x := ⟨x,rfl⟩

theorem patch_diff (x y : Total P D) :
    DifferentiableOn ℂ ((patch P D x).symm.trans (patch P D y))
      ((patch P D x).symm.trans (patch P D y)).source := by
  intro v hv
  let p := (coordTab P D x).symm v
  have hx : v ∈ (coordTab P D x).target := hv.1.1
  have hp : p ∈ (tab P D x.1).target := hv.1.2
  have hj : (tab P D x.1).symm p ∈ (tab P D y.1).source := hv.2.1
  have hy : tab P D y.1 ((tab P D x.1).symm p) ∈ (coordTab P D y).source := hv.2.2
  let _ := prodCharts S D.H
  have := prodTop S D.H
  have dx := (mdifferentiable_chart (I := 𝓘(ℂ, ProdModel S D.H)) (tab P D x.1 x)).mdifferentiableAt_symm hx
  have dy := (mdifferentiable_chart (I := 𝓘(ℂ, ProdModel S D.H)) (tab P D y.1 y)).mdifferentiableAt hy
  have dt : MDifferentiableAt 𝓘(ℂ, ProdModel S D.H) 𝓘(ℂ, ProdModel S D.H)
      (tab P D y.1 ∘ (tab P D x.1).symm) p := by
    rw [modelWithCornersSelf_prod]
    exact tab_diff P D x.1 y.1 p hp hj
  exact (mdifferentiableAt_iff_differentiableAt.mp
    (dy.comp v (dt.comp v dx))).differentiableWithinAt

theorem total_isManifold :
    let _ := totalCharts P D
    IsManifold 𝓘(ℂ, ProdModel S D.H) ⊤ (Total P D) := by
  let _ := totalCharts P D
  apply topAtlas
  intro a b ha hb
  obtain ⟨x,rfl⟩ : a ∈ Set.range (patch P D) := ha
  obtain ⟨y,rfl⟩ : b ∈ Set.range (patch P D) := hb
  exact patch_diff P D x y

def space : ComplexManifold where
  carrier := Total P D
  model := ProdModel S D.H
  charted := totalCharts P D
  smoothAtlas := total_isManifold P D
  hausdorff := hausdorff P D
  countableBasis := countableAtlas P D


section Active
local instance bundled : ChartedSpace (ProdModel S D.H) (Total P D) := totalCharts P D
local instance smooth : IsManifold 𝓘(ℂ,ProdModel S D.H) ⊤ (Total P D) :=
  total_isManifold P D

lemma centerChart (x : Total P D) :
    MDifferentiableAt 𝓘(ℂ,ProdModel S D.H) (productI S D.H) (tab P D x.1) x := by
  let _ := prodCharts S D.H
  have := prodTop S D.H
  unfold productI modelI
  rw [← modelWithCornersSelf_prod]
  rw [mdifferentiableAt_iff_target]
  refine ⟨(tab P D x.1).continuousAt ((baseCover P).center x.1),?_⟩
  exact (mdifferentiable_chart (I := 𝓘(ℂ,ProdModel S D.H)) x).mdifferentiableAt
    (mem_chart_source (ProdModel S D.H) x)

lemma centerInverse (p : S.carrier × D.H.carrier) :
    MDifferentiableAt (productI S D.H) 𝓘(ℂ,ProdModel S D.H) (tab P D p.1).symm p := by
  let x := (tab P D p.1).symm p
  have hp : p ∈ (tab P D p.1).target := ⟨(baseCover P).center p.1,trivial⟩
  have he : tab P D x.1 x = p := (tab P D p.1).right_inv hp
  let _ := prodCharts S D.H
  have := prodTop S D.H
  let c := chartAt (ProdModel S D.H) p
  have hc : p ∈ c.source := mem_chart_source _ _
  have ha : c p ∈ (patch P D x).target := by
    unfold patch coordTab
    rw [he]
    refine ⟨c.map_source hc, ?_⟩
    change c.symm (c p) ∈ (tab P D p.1).target
    rw [c.left_inv hc]
    exact hp
  have hi := (mdifferentiable_chart (I := 𝓘(ℂ,ProdModel S D.H)) x).mdifferentiableAt_symm ha
  have hf := (mdifferentiable_chart (I := 𝓘(ℂ,ProdModel S D.H)) p).mdifferentiableAt hc
  unfold productI modelI
  rw [← modelWithCornersSelf_prod]
  refine (hi.comp p hf).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hc] with v hv
  change (tab P D p.1).symm v = (tab P D p.1).symm ((coordTab P D x).symm (c v))
  unfold coordTab
  rw [he]
  exact congrArg (tab P D p.1).symm (c.left_inv hv).symm

lemma tabForward (i : S.carrier) (x : Total P D) (hx : x ∈ (tab P D i).source) :
    MDifferentiableAt 𝓘(ℂ,ProdModel S D.H) (productI S D.H) (tab P D i) x := by
  let a := tab P D x.1
  have ha : x ∈ a.source := (baseCover P).center x.1
  have hh : a.symm (a x) ∈ (tab P D i).source := by rw [a.left_inv ha]; exact hx
  have ht := tab_diff P D x.1 i (a x) (a.map_source ha) hh
  refine (ht.comp x (centerChart P D x)).congr_of_eventuallyEq ?_
  filter_upwards [a.open_source.mem_nhds ha] with z hz
  exact congrArg (tab P D i) (a.left_inv hz).symm

lemma tabInverse (i : S.carrier) (p : S.carrier × D.H.carrier)
    (hp : p ∈ (tab P D i).target) :
    MDifferentiableAt (productI S D.H) 𝓘(ℂ,ProdModel S D.H) (tab P D i).symm p := by
  let a := tab P D p.1
  let b := tab P D i
  have ha : b.symm p ∈ a.source := (baseCover P).center p.1
  have ht := tab_diff P D i p.1 p hp ha
  refine ((centerInverse P D (a (b.symm p))).comp p ht).congr_of_eventuallyEq ?_
  filter_upwards [b.symm.continuousAt hp |>.eventually_mem
    (a.open_source.mem_nhds ha)] with z hz
  exact (a.left_inv hz).symm


def rightTranslate (g : D.H.carrier) (x : Total P D) : Total P D :=
  ⟨x.1, (show D.H.carrier from x.2) * g⟩

theorem rightLabel (i : S.carrier) (x : Total P D) (g : D.H.carrier) :
    tab P D i (rightTranslate P D g x) = ((tab P D i x).1, (tab P D i x).2 * g) :=
  Prod.ext rfl (mul_assoc (D.q (transG P x.1 i x.1)) x.2 g).symm

theorem rightDiff (g : D.H.carrier) : MDifferentiable
    𝓘(ℂ,ProdModel S D.H) 𝓘(ℂ,ProdModel S D.H) (rightTranslate P D g) := by
  intro x
  let a := tab P D x.1
  let f := rightTranslate P D g
  let r (z : S.carrier × D.H.carrier) := (z.1, z.2 * g)
  have dr : MDifferentiableAt (productI S D.H) (productI S D.H) r (a x) :=
    mdifferentiableAt_fst.prodMk
      ((D.mul_hol _).comp _ (mdifferentiableAt_snd.prodMk mdifferentiableAt_const))
  have hr : r (a x) ∈ a.target := ⟨(baseCover P).center x.1,trivial⟩
  have dt := (tabInverse P D x.1 _ hr).comp x (dr.comp x (centerChart P D x))
  refine dt.congr_of_eventuallyEq ?_
  have hx : x ∈ a.source := (baseCover P).center x.1
  filter_upwards [a.open_source.mem_nhds hx] with z hz
  change f z = a.symm (r (a z))
  have eq : a (f z) = r (a z) := rightLabel P D x.1 z g
  rw [← eq]
  exact (a.left_inv (show f z ∈ a.source from hz)).symm

lemma projDiff : MDifferentiable 𝓘(ℂ,ProdModel S D.H) (modelI S) (core P D).proj :=
  fun x => mdifferentiableAt_fst.comp x (centerChart P D x)

/-- The projected principal geometry in the actual manifold model of
Theorem 2.37. Neither its existence nor its change of frame is an input. -/
def bundle : PrincipalGeometry (space P D) S D.H where
  projection := ⟨(core P D).proj, projDiff P D⟩
  chart := (core P D).localTriv
  covers := (baseCover P).center
  forward := tabForward P D
  inverse := tabInverse P D
  right g := ⟨rightTranslate P D g, rightDiff P D g⟩
  right_over _ _ := rfl
  right_label i x _ g := congrArg Prod.snd (rightLabel P D i x g)
  mul_hol := D.mul_hol
  inv_hol := D.inv_hol

theorem domain_eq : (baseCover (bundle P D)).U = (baseCover P).U := rfl

theorem label_change (i j s : S.carrier)
    (hi : s ∈ (baseCover P).U i) (hj : s ∈ (baseCover P).U j) :
    transG (bundle P D) i j s = D.q (transG P i j s) := by
  change (tab P D j ((tab P D i).symm (s,1))).2 = _
  rw [transition P D i j (s,1) hi hj]
  exact mul_one _

end Active
end Reduction
end ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields
end
