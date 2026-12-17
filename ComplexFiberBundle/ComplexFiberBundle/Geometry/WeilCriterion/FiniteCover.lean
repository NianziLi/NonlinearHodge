import ComplexFiberBundle.Geometry.WeilCriterion.SmallDiscs
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
noncomputable section
open Set Filter Topology Metric
open scoped Manifold
namespace ComplexFiberBundle.Geometry.WeilCriterion
set_option maxHeartbeats 2400000
local notation "IC" => 𝓘(ℂ, ℂ)
namespace Disc

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold IC ⊤ S]

/-- For each point choose an actual holomorphic chart sending it to zero. -/
def origin (x : S) : Coord S :=
  (chartAt ℂ x).trans (Homeomorph.subRight ((chartAt ℂ x) x)).toOpenPartialHomeomorph

omit [IsManifold IC ⊤ S] in
theorem origin_source (x : S) : (origin x).source = (chartAt ℂ x).source := by
  ext y
  change (y ∈ (chartAt ℂ x).source ∧ (chartAt ℂ x) y ∈ (univ : Set ℂ)) ↔ y ∈ (chartAt ℂ x).source
  simp

omit [IsManifold IC ⊤ S] in
theorem origin_mem (x : S) : x ∈ (origin x).source := by
  rw [origin_source]; exact mem_chart_source _ _

omit [IsManifold IC ⊤ S] in
theorem origin_zero (x : S) : origin x x = 0 :=
  sub_self ((chartAt ℂ x) x)

theorem origin_hol (x : S) : (origin x).MDifferentiable IC IC := by
  have ha : (chartAt ℂ x).MDifferentiable IC IC := mdifferentiable_chart _
  constructor
  · rw [origin_source]
    exact ha.1.sub mdifferentiableOn_const
  · apply ha.2.comp
    · exact (mdifferentiableOn_id.add mdifferentiableOn_const :
        MDifferentiableOn IC IC (fun z : ℂ => z + (chartAt ℂ x) x) _)
    · exact fun _ hz => hz.2

/-- A small enough disc avoids a given closed set or is entirely
contained and convex in the coordinates defined around that set. -/
theorem compatible_small (x y : S) (K : Set S) (hK : IsClosed K)
    (hs : K ⊆ (chartAt ℂ y).source) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (patch (origin x) r ∩ K).Nonempty →
      patch (origin x) r ⊆ (chartAt ℂ y).source ∧
      Convex ℝ (chartAt ℂ y '' patch (origin x) r) := by
  by_cases hx : x ∈ K
  · filter_upwards [patch_convex (origin_hol x)
      (show (chartAt ℂ y).MDifferentiable IC IC from mdifferentiable_chart _)
      (origin_mem x) (origin_zero x) (hs hx)] with _ hr
    exact fun _ => hr
  · filter_upwards [shrinks (origin_mem x) (origin_zero x) (hK.isOpen_compl.mem_nhds hx)]
      with _ hr
    rintro ⟨z,hz,hz'⟩
    exact (hr hz hz').elim

variable [T2Space S] [CompactSpace S]
omit [IsManifold IC ⊤ S] in
theorem closed_atlas :
    ∃ (t : Finset S) (K : S → Set S), (∀ x, ∃ y ∈ t, x ∈ K y) ∧
      ∀ y, IsClosed (K y) ∧ K y ⊆ (chartAt ℂ y).source := by
  choose K hk hclosed hsub using fun x : S =>
    exists_mem_nhds_isClosed_subset ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source _ _))
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hk x)⟩)
  refine ⟨t,K,fun x => ?_,fun y => ⟨hclosed y,hsub y⟩⟩
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨y,hy,interior_subset hx⟩

/-- Every member of the refinement seen by one of the closed atlas
sets is convex in its chart. The radii may simultaneously be made
subordinate to any collection of neighbourhoods. -/
theorem family (U : S → Set S) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (P : Finset S) (r : S → ℝ),
    (∀ x, 0 < r x ∧ ball (0:ℂ) (r x) ⊆ (origin x).target ∧
      patch (origin x) (r x) ⊆ U x) ∧
    (∀ s, ∃ x ∈ P, s ∈ patch (origin x) (r x)) ∧
    ∀ s, ∃ c : Coord S, ∀ x, s ∈ patch (origin x) (r x) →
      patch (origin x) (r x) ⊆ c.source ∧ Convex ℝ (c '' patch (origin x) (r x)) := by
  classical
  obtain ⟨t,K,hK,hc⟩ := closed_atlas (S := S)
  have aux (x : S) :
      ∃ r : ℝ, (0 < r ∧ ball (0:ℂ) r ⊆ (origin x).target ∧
        patch (origin x) r ⊆ U x) ∧
        ∀ j ∈ t, (patch (origin x) r ∩ K j).Nonempty →
          patch (origin x) r ⊆ (chartAt ℂ j).source ∧
          Convex ℝ (chartAt ℂ j '' patch (origin x) r) := by
    have h0 : (0:ℂ) ∈ (origin x).target :=
      (origin_zero x) ▸ (origin x).map_source (origin_mem x)
    obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp ((origin x).open_target.mem_nhds h0)
    have hall := (Filter.eventually_all_finite t.finite_toSet).mpr
      (fun y _ => compatible_small x y _ (hc y).1 (hc y).2)
    apply Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,
      shrinks (origin_mem x) (origin_zero x) (hU x), hall] with r hr hr' hu hh
    exact ⟨⟨hr,(ball_subset_ball hr'.le).trans hB,hu⟩,hh⟩
  choose r hr hh using aux
  obtain ⟨P,hP⟩ := isCompact_univ.elim_finite_subcover (fun x => patch (origin x) (r x))
    (fun x => patch_open _ _) (fun x _ => mem_iUnion.mpr
      ⟨x,origin_mem x,show origin x x ∈ ball (0 : ℂ) (r x) by
        rw [origin_zero]; exact mem_ball_self (hr x).1⟩)
  refine ⟨P,r,hr,?_,fun s => ?_⟩
  · intro s
    obtain ⟨x,hx,hs⟩ := mem_iUnion₂.mp (hP (mem_univ s))
    exact ⟨x,hx,hs⟩
  obtain ⟨y,hy,hm⟩ := hK s
  exact ⟨chartAt ℂ y,fun x hx => hh x y hy ⟨s,hx,hm⟩⟩

omit [ChartedSpace ℂ S] [IsManifold IC ⊤ S] [T2Space S] [CompactSpace S] in
theorem inter_convex {c : Coord S} {A B : Set S}
    (a : A ⊆ c.source ∧ Convex ℝ (c '' A)) (b : B ⊆ c.source ∧ Convex ℝ (c '' B)) :
    A ∩ B ⊆ c.source ∧ Convex ℝ (c '' (A ∩ B)) := by
  have he : c '' (A ∩ B) = (c '' A) ∩ (c '' B) := by
    apply Set.Subset.antisymm (Set.image_inter_subset ..)
    rintro z ⟨⟨x,hx,hz⟩,⟨y,hy,hz'⟩⟩
    have heq := c.injOn (a.1 hx) (b.1 hy) (hz.trans hz'.symm)
    exact ⟨x,⟨hx,heq.symm ▸ hy⟩,hz⟩
  exact ⟨fun _ hx => a.1 hx.1,he.symm ▸ a.2.inter b.2⟩

omit [ChartedSpace ℂ S] [IsManifold IC ⊤ S] [T2Space S] [CompactSpace S] in
theorem contractible {c : Coord S} {A : Set S}
    (a : A ⊆ c.source ∧ Convex ℝ (c '' A)) (h : A.Nonempty) : ContractibleSpace A := by
  let : ContractibleSpace (c '' A) := a.2.contractibleSpace (h.image _)
  exact (c.homeomorphOfImageSubsetSource a.1 rfl).contractibleSpace

end Disc
end ComplexFiberBundle.Geometry.WeilCriterion
end
