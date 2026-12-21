import NonlinearBKNMorphism.Geometry.Subfibrations.FiberSubmanifold
import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleCollapse
import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleInverse

/-!
# Local product maps on the actual level set

In a projection chart the second component of the retraction is
read in the slice chart, and the first component is unchanged.
The coordinate test then applies along the entire central fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ProperBundle

open Filter Set Topology Coupling.Global
open scoped Manifold ContDiff

variable {B W T S : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [TopologicalSpace T] [ChartedSpace (B × W) T]
  [TopologicalSpace S] [ChartedSpace B S]
  {f : T → S} {s : S} (C : FiberCoordinates B W f s)

local notation "Y" => {x : T // f x = s}
local notation "K" => Set.preimage f (Singleton.singleton s)
local notation "E" => B × W
local notation "IT" => 𝓘(ℝ,B × W)

private theorem level (x : Y) (t : T) (ht : t ∈ (C.c x).source) :
    t ∈ K ↔ (C.c x t).1 = chartAt B s s := by
  rw [C.projects x t ht]
  exact ⟨congrArg (chartAt B s),(chartAt B s).injOn (C.maps x t ht) (mem_chart_source B s)⟩

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ W]

local instance baseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance fiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

include C in
theorem retract [T2Space T] [IsManifold IT ∞ T] (hk : IsCompact K) :
    ∃ A : Move E K, ∀ x ∈ K, ∀ᶠ t in 𝓝 x, A.act t ∈ K := by
  apply finite_moves hk
  intro t ht
  let x : Y := ⟨t,ht⟩
  exact chart_move (C.c x) (C.forward x) (C.inverse x) (chartAt B s s)
    (level C x) t (C.mem x) ht

include C in
theorem product_local [IsManifold 𝓘(ℝ,B) ∞ S] (A : Move E K)
    (R : T → Y) (hR : ∀ x ∈ K, ∀ᶠ t in 𝓝 x, (R t).val = A.act t) (x : Y) :
    letI := C.charts
    letI : ChartedSpace E (S × Y) := prodChartedSpace B S W Y
    IsLocalDiffeomorphAt IT IT ∞ (fun t => (f t,R t)) x.val := by
  let _ := C.charts
  let _ := C.manifold
  let _ := Graphs.realBaseSmooth W Y
  let _ : ChartedSpace E (S × Y) := prodChartedSpace B S W Y
  let _ : IsManifold IT ∞ (S × Y) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,W)) S Y
  let c := C.c x
  let d := chartAt E (s,x)
  let p := c x.val
  let H (t : T) := (f t,R t)
  let k (y : E) := (y.1,(c (A.act (c.symm y))).2)
  have hp : p ∈ c.target := c.map_source (C.mem x)
  have hc : c.symm p = x.val := c.left_inv (C.mem x)
  have hv := A.smooth x.val x.property
  have ha : A.act x.val ∈ c.source := by rw [A.fix x.val x.property]; exact C.mem x
  have hh := hv.and ((hR x.val x.property).and
    (hv.self_of_nhds.continuousAt.eventually (c.open_source.eventually_mem ha)))
  rw [← hc] at hh
  apply coordinate_test (k := k) c d (C.mem x) (C.forward x) (C.inverse x)
    contMDiffOn_chart contMDiffOn_chart_symm
  · filter_upwards [c.open_target.eventually_mem hp,(c.continuousAt_symm hp).eventually hh]
      with y hy h
    have ht := c.map_target hy
    have hr : R (c.symm y) ∈ (C.restrict x).r.source := by
      rw [(C.restrict x).source,mem_preimage,h.2.1]
      exact h.2.2
    have hd : H (c.symm y) ∈ d.source := ⟨C.maps x _ ht,hr⟩
    have he : d (H (c.symm y)) = k y := by
      apply Prod.ext
      · change chartAt B s (f (c.symm y)) = y.1
        rw [← C.projects x _ ht]
        exact congrArg Prod.fst (c.right_inv hy)
      · change (C.restrict x).r (R (c.symm y)) = (c (A.act (c.symm y))).2
        rw [(C.restrict x).snd,h.2.1]
    refine ⟨⟨he ▸ d.map_source hd,by rw [← he]; exact (d.left_inv hd).symm⟩,?_⟩
    have hd' : ContDiffAt ℝ ∞ (c ∘ A.act ∘ c.symm) y :=
      contMDiffAt_iff_contDiffAt.mp (((C.forward x).contMDiffAt
        (c.open_source.mem_nhds h.2.2)).comp y (h.1.comp y
          ((C.inverse x).contMDiffAt (c.open_target.mem_nhds hy))))
    exact contDiffAt_fst.prodMk hd'.snd
  · exact fun _ => rfl
  · have hm : p.2 ∈ (C.restrict x).r.target := by
      rw [(C.restrict x).target]
      change (chartAt B s s,p.2) ∈ c.target
      rw [← (level C x x.val (C.mem x)).mp x.property]
      exact hp
    filter_upwards [(C.restrict x).r.open_target.eventually_mem hm] with w hw
    have ht : ((c x.val).1,w) ∈ c.target := by
      rw [(C.restrict x).target] at hw
      rw [(level C x x.val (C.mem x)).mp x.property]
      exact hw
    have hK : c.symm ((c x.val).1,w) ∈ K := by
      rw [level C x _ (c.map_target ht)]
      exact (congrArg Prod.fst (c.right_inv ht)).trans ((level C x x.val (C.mem x)).mp x.property)
    change k ((c x.val).1,w) = _
    simp only [k,A.fix _ hK,c.right_inv ht]

end NonlinearBKNMorphism.Subfibrations.ProperBundle

