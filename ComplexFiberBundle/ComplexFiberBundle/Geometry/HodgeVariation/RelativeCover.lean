import ComplexFiberBundle.Geometry.HodgeVariation.DiskFamily
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicLimitCriteria

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ σ : Type} {Λ : Type*} {D : CurveDisks X ι}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {Y : Type*} [TopologicalSpace Y]

open SurfaceMarking.MarkedSeparation
set_option maxHeartbeats 2400000

/-- Total-space charts over a cover of the marked central curve.
The index set need not be finite. -/
structure RelativeCover (V : Λ → Set X) (A : Type*) [NormedAddCommGroup A]
    [NormedSpace ℂ A] (Y : Type*) [TopologicalSpace Y] where
  p : Y → A
  m : X → Y
  e : Λ → OpenPartialHomeomorph X ℂ
  E : Λ → OpenPartialHomeomorph Y (A × ℂ)
  mem : ∀ i x, x ∈ V i → m x ∈ (E i).source
  center : ∀ i x, x ∈ V i → E i (m x) = (0,e i x)
  fst : ∀ i y, y ∈ (E i).source → (E i y).1 = p y
  hol : ∀ i j x, x ∈ V i → x ∈ V j → AnalyticAt ℂ (E j ∘ (E i).symm) (0,e i x)
  adapted : ∀ i x, x ∈ V i → Adapted (e i) x

namespace RelativeCover
variable {V : Λ → Set X} (L : RelativeCover V A Y)

/-- Normalize relative charts by fixed changes of their second coordinates. -/
def normalize (D : CurveDisks X ι) (a : ι → Λ) (φ : ι → OpenPartialHomeomorph ℂ ℂ)
    (hs : ∀ i, (D.d i).inner 2 ⊆ V (a i))
    (hc : ∀ i x, x ∈ (D.d i).inner 2 →
      L.e (a i) x ∈ (φ i).source ∧ φ i (L.e (a i) x) = D.e i x ∧
      AnalyticAt ℂ (φ i) (L.e (a i) x) ∧ AnalyticAt ℂ (φ i).symm (D.e i x)) :
    DiskFamily D A Y where
  p := L.p
  m := L.m
  E i := (L.E (a i)).trans ((OpenPartialHomeomorph.refl A).prod (φ i))
  mem i x hx := by
    refine ⟨L.mem _ _ (hs i hx),?_⟩
    change L.E (a i) (L.m x) ∈ ((OpenPartialHomeomorph.refl A).prod (φ i)).source
    rw [L.center _ _ (hs i hx)]
    exact ⟨mem_univ _,(hc i x hx).1⟩
  center i x hx := by
    change ((L.E (a i) (L.m x)).1, φ i (L.E (a i) (L.m x)).2) = _
    rw [L.center _ _ (hs i hx)]
    exact Prod.ext rfl (hc i x hx).2.1
  fst i y hy := L.fst _ _ hy.1
  hol i j x hi hj := by
    let f := fun u : A × ℂ => (u.1,(φ i).symm u.2)
    let g := L.E (a j) ∘ (L.E (a i)).symm
    let h := fun u : A × ℂ => (u.1,φ j u.2)
    have hf : AnalyticAt ℂ f (0,D.e i x) :=
      analyticAt_fst.prod ((hc i x hi).2.2.2.comp (f := fun u : A × ℂ => u.2) analyticAt_snd)
    have hf₀ : f (0,D.e i x) = (0,L.e (a i) x) := by
      unfold f
      rw [← (hc i x hi).2.1]
      exact Prod.ext rfl ((φ i).left_inv (hc i x hi).1)
    have hg : AnalyticAt ℂ g (0,L.e (a i) x) := L.hol _ _ x (hs i hi) (hs j hj)
    have hg₀ : g (0,L.e (a i) x) = (0,L.e (a j) x) := by
      unfold g
      rw [← L.center _ _ (hs i hi),Function.comp_apply,(L.E _).left_inv (L.mem _ _ (hs i hi)),
        L.center _ _ (hs j hj)]
    have hh : AnalyticAt ℂ h (0,L.e (a j) x) :=
      analyticAt_fst.prod ((hc j x hj).2.2.1.comp (f := fun u : A × ℂ => u.2) analyticAt_snd)
    exact (hh.comp_of_eq hg hg₀).comp_of_eq hf hf₀

private theorem change_hol {a b : OpenPartialHomeomorph X ℂ} {x : X}
    (ha : Adapted a x) (hb : Adapted b x) : AnalyticAt ℂ (b ∘ a.symm) (a x) := by
  have hh := hb.2.2.comp_of_eq ha.2.1 (by rw [Function.comp_apply,a.left_inv ha.1])
  apply hh.congr
  have hm : (chartAt ℂ x).source ∈ 𝓝 (a.symm (a x)) := by
    rw [a.left_inv ha.1]
    exact (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  filter_upwards [(a.continuousAt_symm (a.map_source ha.1)).preimage_mem_nhds hm] with z hz
  exact congrArg b ((chartAt ℂ x).left_inv hz)

/-- The fixed holomorphic coordinate comparison on the central fiber is
used, unchanged in the base direction, in all nearby fibers. -/
def onDisks (D : CurveDisks X ι) (a : ι → Λ) (hs : ∀ i, (D.d i).inner 2 ⊆ V (a i)) :
    DiskFamily D A Y :=
  L.normalize D a (fun i => (L.e (a i)).symm.trans (D.e i)) hs (by
    intro i x hx
    have he := L.adapted _ x (hs i hx)
    have hd : Adapted (D.e i) x :=
      ⟨hx.1,(D.d i).inverse x hx.1,(D.d i).forward x hx.1⟩
    have h := (L.e (a i)).left_inv he.1
    have hg := change_hol he hd
    have hh := change_hol hd he
    refine ⟨⟨(L.e (a i)).map_source he.1,?_⟩,congrArg (D.e i) h,
      hg,hh⟩
    change (L.e (a i)).symm (L.e (a i) x) ∈ (D.e i).source
    rw [h]
    exact hd.1)

end RelativeCover

namespace DiskRefinement
variable {c : κ → ι} {U : κ → Set X} {V : Λ → Set X}
  (F : DiskRefinement D c U V σ)

theorem inner_mem (i : σ) {x : X} (hx : x ∈ (F.disks.d i).inner 2) :
    x ∈ U (F.index i) ∩ V (F.source i) :=
  F.sub i ⟨hx.1,ball_subset_closedBall hx.2⟩

def sourceFamily (L : RelativeCover V A Y) : DiskFamily F.disks A Y :=
  L.onDisks F.disks F.source (fun i _ hx => (F.inner_mem i hx).2)

theorem trial [Fintype σ] [T2Space X] (L : RelativeCover V A Y) :
    F.disks.tangentAtlas.Trial (F.sourceFamily L).trans :=
  (F.sourceFamily L).trial

end DiskRefinement
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
