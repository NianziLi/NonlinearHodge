import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# A smooth retraction near a compact fiber

In one projection chart move the base coordinate to its central
value with a smooth cutoff. The move fixes the whole central fiber.
Consequently the finite composition still fixes that fiber and
maps a neighborhood of it into the fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ProperBundle

open Filter Set Topology
open scoped Manifold ContDiff

variable {T E : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E T]
  {K : Set T}

/-- A map fixing the fiber, smooth on a neighborhood of the fiber.
Its behavior away from that neighborhood will not matter. -/
structure Move (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E T] (K : Set T) where
  act : T → T
  fix : ∀ x ∈ K, act x = x
  smooth : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ act y

def Move.thenMove (A B : Move E K) : Move E K where
  act := B.act ∘ A.act
  fix x hx := by rw [Function.comp_apply,A.fix x hx,B.fix x hx]
  smooth x hx := by
    have hc := (A.smooth x hx).self_of_nhds.continuousAt
    have hb := B.smooth x hx
    rw [← A.fix x hx] at hb
    filter_upwards [A.smooth x hx,hc.eventually hb] with y ha h
    exact h.comp y ha

theorem finite_moves (hk : IsCompact K)
    (h : ∀ x ∈ K, ∃ A : Move E K, ∀ᶠ y in 𝓝 x, A.act y ∈ K) :
    ∃ A : Move E K, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, A.act y ∈ K := by
  classical
  choose A hA using fun x : K => h x x.property
  let U : K → Set T := fun x => interior ((A x).act ⁻¹' K)
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U (fun _ => isOpen_interior) (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hA ⟨x,hx⟩)⟩)
  have aux (s : Finset K) : ∃ B : Move E K, ∀ i ∈ s, ∀ x ∈ K, x ∈ U i →
      ∀ᶠ y in 𝓝 x, B.act y ∈ K := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⟨id,fun _ _ => rfl,fun _ _ => Eventually.of_forall fun _ => contMDiffAt_id⟩,
        fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    | @insert i s hi ih =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨B.thenMove (A i),?_⟩
      intro j hj x hx hx'
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hh : ∀ᶠ y in 𝓝 (B.act x), (A j).act y ∈ K := by
          rw [B.fix x hx]
          exact mem_interior_iff_mem_nhds.mp hx'
        exact (B.smooth x hx).self_of_nhds.continuousAt.eventually hh
      · filter_upwards [hB j hj x hx hx'] with y hy
        exact ((A i).fix _ hy).symm ▸ hy
  obtain ⟨B,hB⟩ := aux t
  refine ⟨B,fun x hx => ?_⟩
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (ht hx)
  exact hB i hi x hx hx'

variable [FiniteDimensional ℝ E] [T2Space T] [IsManifold 𝓘(ℝ,E) ∞ T]
  {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local step, using only the projection formula for the level set. -/
theorem chart_move (e : OpenPartialHomeomorph T (B × V))
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,B × V) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞ e.symm e.target)
    (a : B) (hl : ∀ y ∈ e.source, y ∈ K ↔ (e y).1 = a)
    (x : T) (hx : x ∈ e.source) (hk : x ∈ K) :
    ∃ A : Move E K, ∀ᶠ y in 𝓝 x, A.act y ∈ K := by
  classical
  obtain ⟨β,_,hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,E)) x).mem_iff.mp
    (e.open_source.mem_nhds hx)
  let P : ℝ × (B × V) → B × V := fun z => (z.2.1 + z.1 • (a-z.2.1),z.2.2)
  have hp : ContDiff ℝ ∞ P := by unfold P; fun_prop
  let g : T → B × V := fun y => P (β y,e y)
  let r := fun y => if y ∈ e.source then e.symm (g y) else y
  have hg (y : T) (hy : y ∈ e.source) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B × V) ∞ g y :=
    hp.contDiffAt.comp_contMDiffAt
      (β.contMDiffAt.prodMk_space (he.contMDiffAt (e.open_source.mem_nhds hy)))
  have eq (y : T) (hy : y ∈ e.source) (h : y ∈ K) : g y = e y := by
    change ((e y).1 + β y • (a-(e y).1),(e y).2) = _
    rw [← (hl y hy).mp h,sub_self,smul_zero,add_zero]
  have fix (y : T) (h : y ∈ K) : r y = y := by
    dsimp only [r]
    split
    next hy => rw [eq y hy h,e.left_inv hy]
    next => rfl
  have reg (y : T) (h : y ∈ K) : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ r z := by
    by_cases hy : y ∈ e.source
    · have ht : g y ∈ e.target := by rw [eq y hy h]; exact e.map_source hy
      filter_upwards [e.open_source.eventually_mem hy,(hg y hy).continuousAt.eventually
        (e.open_target.eventually_mem ht)] with z hz hz'
      apply ((hi.contMDiffAt (e.open_target.mem_nhds hz')).comp z (hg z hz)).congr_of_eventuallyEq
      filter_upwards [e.open_source.eventually_mem hz] with t ht'
      exact ite_eq_left ht'
    · have hn : y ∉ tsupport β := fun h' => hy (hβ h')
      filter_upwards [(isClosed_tsupport β).isOpen_compl.eventually_mem hn] with z hz
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport β).isOpen_compl.eventually_mem hz] with t ht
      have h₀ : β t = 0 := notMem_tsupport_iff_eventuallyEq.mp ht |>.self_of_nhds
      by_cases ht' : t ∈ e.source
      · have heq : g t = e t := by simp [g,P,h₀]
        exact (ite_eq_left ht').trans ((congrArg e.symm heq).trans (e.left_inv ht'))
      · exact ite_eq_right ht'
  have hx' : g x ∈ e.target := by rw [eq x hx hk]; exact e.map_source hx
  refine ⟨⟨r,fix,reg⟩,?_⟩
  filter_upwards [e.open_source.eventually_mem hx,β.eventuallyEq_one,
    (hg x hx).continuousAt.eventually (e.open_target.eventually_mem hx')] with y hy hb ht
  rw [show r y = e.symm (g y) from ite_eq_left hy,hl _ (e.map_target ht),e.right_inv ht]
  change (e y).1 + β y • (a - (e y).1) = a
  rw [show β y = 1 from hb,one_smul,add_sub_cancel]

end NonlinearBKNMorphism.Subfibrations.ProperBundle

