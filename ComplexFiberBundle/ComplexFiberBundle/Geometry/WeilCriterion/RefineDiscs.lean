import ComplexFiberBundle.Geometry.WeilCriterion.GoodDiscs
import ComplexFiberBundle.Geometry.WeilCriterion.FiniteCover

noncomputable section
open Set Filter Topology Metric TopologicalSpace
open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
namespace ComplexFiberBundle.Geometry.WeilCriterion
set_option maxHeartbeats 2400000
local notation "IC" => 𝓘(ℂ, ℂ)
namespace Disc
variable {S : Type} [TopologicalSpace S]

def small (a : Coord S) (r : ℝ) : Coord S := a.restr (patch a r)

theorem small_source (a : Coord S) (r : ℝ) : (small a r).source = patch a r :=
  (a.restr_source' _ (patch_open _ _)).trans (inter_eq_self_of_subset_right fun _ h => h.1)

theorem small_target (a : Coord S) {r : ℝ} (hr : ball 0 r ⊆ a.target) :
    (small a r).target = ball 0 r := by
  rw [small, a.restr_target, (patch_open a r).interior_eq]
  ext z
  constructor
  · intro h
    have hz : a (a.symm z) ∈ ball (0 : ℂ) r := h.2.2
    rwa [a.right_inv h.1] at hz
  · intro h
    exact ⟨hr h, a.map_target (hr h), show a (a.symm z) ∈ ball (0 : ℂ) r by
      rwa [a.right_inv (hr h)]⟩

variable [ChartedSpace ℂ S] [IsManifold IC ⊤ S] [T2Space S] [CompactSpace S]

/-- Refine an arbitrary cover of a compact complex curve by finitely many
holomorphic coordinate discs with contractible nonempty double and triple
overlaps. The change operators are the derivatives of these actual charts. -/
theorem good_discs_exist {α : Type*} (U : α → Opens S) (hc : ∀ s, ∃ i, s ∈ U i) :
    ∃ (t : Finset S) (O : t → Opens S) (J : t → t → S → ℂ →L[ℂ] ℂ),
      Nonempty (GoodDiscs O J) ∧ ∀ i, ∃ j, O i ≤ U j := by
  choose i hi using hc
  obtain ⟨t,r,hr,hc',hv⟩ := family (fun x => U (i x)) (fun x => (U _).isOpen.mem_nhds (hi x))
  let O : t → Opens S := fun x => ⟨patch (origin x.val) (r x.val),patch_open _ _⟩
  let a := fun x : t => small (origin x.val) (r x.val)
  let J := fun x y : t => fun s => fderiv ℂ (a y ∘ (a x).symm) (a x s)
  refine ⟨t,O,J,?_,fun x => ⟨i x.val,(hr x.val).2.2⟩⟩
  have hol (x : t) : MDifferentiableOn IC IC (a x) (O x) :=
    (origin_hol x.val).1.mono (fun _ hy => hy.1)
  have inv (x : t) : MDifferentiableOn IC IC (a x).symm (a x).target := by
    have hsub : (a x).target ⊆ (origin x.val).target := by
      rw [show (a x).target = ball 0 (r x.val) from small_target _ (hr x.val).2.1]
      exact (hr x.val).2.1
    exact (origin_hol x.val).2.mono hsub
  let e : CurveFrames O J := ⟨a,fun _ => small_source _ _,hol,inv,fun _ _ _ _ _ => rfl⟩
  refine ⟨⟨e,?_,fun x => ⟨r x.val,small_target _ (hr x.val).2.1⟩,?_,?_⟩⟩
  · intro s
    obtain ⟨x,hx,hs⟩ := hc' s
    exact ⟨⟨x,hx⟩,hs⟩
  · intro x y h
    obtain ⟨s,hx,hy⟩ := h
    obtain ⟨c,H⟩ := hv s
    have : ContractibleSpace ↥((O x : Set S) ∩ O y) :=
      contractible (inter_convex (H x.val hx) (H y.val hy)) ⟨s,hx,hy⟩
    infer_instance
  · intro x y z
    by_cases h : ((O x : Set S) ∩ O y ∩ O z).Nonempty
    · obtain ⟨s,⟨hx,hy⟩,hz⟩ := h
      obtain ⟨c,H⟩ := hv s
      have : ContractibleSpace ↥((O x : Set S) ∩ O y ∩ O z) :=
        contractible (inter_convex (inter_convex (H x.val hx) (H y.val hy)) (H z.val hz))
          ⟨s,⟨hx,hy⟩,hz⟩
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact isPreconnected_empty

end Disc
end ComplexFiberBundle.Geometry.WeilCriterion
end
