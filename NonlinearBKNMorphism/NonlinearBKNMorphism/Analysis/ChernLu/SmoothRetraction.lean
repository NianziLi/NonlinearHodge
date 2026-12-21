import NonlinearBKNMorphism.Cohomology.Sections.SmoothPatch

/-!
# Smoothing sections by local fiber retractions

Near each base point a smooth operation transports a nearby fiber to
the prescribed fiber. It is the identity on points already over the
right base point. Applying it after each local smoothing retains the
section property without requiring a global interpolation in the fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Smoothing

open Filter Set Function
open scoped Topology ContDiff Manifold

variable {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [CompactSpace M] [T2Space M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "IM" => 𝓘(ℝ,E)
local notation "JN" => 𝓘(ℝ,F)

structure Retraction (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : N → M) (s : M) where
  U : Set M
  opened : IsOpen U
  center : s ∈ U
  Q : M × N → N
  smooth : ∀ x ∈ U, ∀ y, f y ∈ U →
    ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,F)) 𝓘(ℝ,F) ∞ Q (x,y)
  projects : ∀ x ∈ U, ∀ y, f y ∈ U → f (Q (x,y)) = x
  fixed : ∀ x ∈ U, ∀ y, f y = x → Q (x,y) = y

private theorem patch_section {f : N → M} (hf : Continuous f) {s : M} (a : Retraction E F f s)
    {u : M → N} (hu : Continuous u) (hs : ∀ x, f (u x) = x)
    (χ : SmoothBumpFunction IM s) (hx : tsupport χ ⊆ a.U)
    (p : N) (he : ∀ x ∈ tsupport χ, u x ∈ (chartAt F p).source)
    {R : Set (M × N)} (ho : IsOpen R) (hR : ∀ x, (x,u x) ∈ R) :
    ∃ g : M → N, Continuous g ∧ (∀ x, f (g x) = x) ∧ (∀ x, (x,g x) ∈ R) ∧
      ∀ x, (χ =ᶠ[𝓝 x] (1 : M → ℝ)) ∨ ContMDiffAt IM JN ∞ u x →
        ContMDiffAt IM JN ∞ g x := by
  classical
  let T := {z : M × N | f z.2 ∈ a.U ∧ (z.1,a.Q z) ∈ R}
  let W := (tsupport χ)ᶜ ×ˢ (univ : Set N) ∪ interior T
  have hw : IsOpen W := (isClosed_tsupport _ |>.isOpen_compl |>.prod isOpen_univ).union
    isOpen_interior
  have hw' (x : M) : (x,u x) ∈ W := by
    by_cases h : x ∈ tsupport χ
    · have ht : f (u x) ∈ a.U := by rw [hs]; exact hx h
      have hm := (a.smooth x (hx h) _ ht).continuousAt
      apply Or.inr
      apply mem_interior_iff_mem_nhds.mpr
      have hr : (x,a.Q (x,u x)) ∈ R := by rw [a.fixed x (hx h) _ (hs x)]; exact hR x
      have ha : ContinuousAt (fun z : M × N => f z.2) (x,u x) :=
        (hf.comp continuous_snd).continuousAt
      have hb : ContinuousAt (fun z : M × N => (z.1,a.Q z)) (x,u x) :=
        continuousAt_fst.prodMk_nhds hm
      exact inter_mem (ha.preimage_mem_nhds (a.opened.mem_nhds ht))
        (hb.preimage_mem_nhds (ho.mem_nhds hr))
    · exact Or.inl ⟨h,trivial⟩
  obtain ⟨g,hg,hg₀,hgW,hg'⟩ := smooth_patch IM hu χ p he hw hw'
  let G := fun x => if x ∈ a.U then a.Q (x,g x) else g x
  have ht (x) (h : x ∈ tsupport χ) : (x,g x) ∈ T :=
    interior_subset ((hgW x).resolve_left fun he => he.1 h)
  have hu' (x) (h : x ∈ a.U) : f (g x) ∈ a.U := by
    by_cases hm : x ∈ tsupport χ
    · exact (ht x hm).1
    · rw [hg₀ hm,hs]
      exact h
  have hin (x) (h : x ∈ a.U) : G =ᶠ[𝓝 x] a.Q ∘ fun t => (t,g t) := by
    filter_upwards [a.opened.eventually_mem h] with y hy
    exact ite_eq_left hy
  have hout (x) (h : x ∉ tsupport χ) : G =ᶠ[𝓝 x] u := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem h] with y hy
    dsimp only [G]
    rw [hg₀ hy]
    split
    · exact a.fixed y (by assumption) _ (hs y)
    · rfl
  refine ⟨G,continuous_iff_continuousAt.mpr fun x => ?_,fun x => ?_,fun x => ?_,fun x h => ?_⟩
  · by_cases h : x ∈ tsupport χ
    · have ha : ContinuousAt (fun y => (y,g y)) x :=
        continuousAt_id.prodMk_nhds hg.continuousAt
      exact ((a.smooth x (hx h) _ (hu' x (hx h))).continuousAt.comp
        (f := fun y => (y,g y)) ha).congr (hin x (hx h)).symm
    · exact hu.continuousAt.congr (hout x h).symm
  · by_cases h : x ∈ tsupport χ
    · rw [(hin x (hx h)).self_of_nhds]
      exact a.projects x (hx h) _ (ht x h).1
    · rw [(hout x h).self_of_nhds,hs]
  · by_cases h : x ∈ tsupport χ
    · rw [(hin x (hx h)).self_of_nhds]
      exact (ht x h).2
    · rw [(hout x h).self_of_nhds]
      exact hR x
  · by_cases hm : x ∈ tsupport χ
    · exact ((a.smooth x (hx hm) _ (ht x hm).1).comp x
        (contMDiffAt_id.prodMk (hg' x h))).congr_of_eventuallyEq (hin x (hx hm))
    · have heq := (hout x hm).trans
        (hg₀.eventuallyEq_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hm)).symm
      exact (hg' x h).congr_of_eventuallyEq heq

/-- A continuous section over a compact manifold may be smoothed if the
projection admits smooth retractions in local product neighborhoods. -/
theorem smooth_section {f : N → M} (hf : Continuous f)
    (a : ∀ s : M, Retraction E F f s) {u : M → N}
    (hu : Continuous u) (hs : ∀ x, f (u x) = x) :
    ∃ g : M → N, ContMDiff IM JN ∞ g ∧ ∀ x, f (g x) = x := by
  classical
  let U (i : M) := (chartAt F (u i)).source
  have hex (i : M) : ∃ χ : SmoothBumpFunction IM i,
      tsupport χ ⊆ (a i).U ∩ u ⁻¹' U i := by
    have h : (a i).U ∩ u ⁻¹' U i ∈ 𝓝 i :=
      inter_mem ((a i).opened.mem_nhds (a i).center)
        (hu.continuousAt.preimage_mem_nhds
          ((chartAt F (u i)).open_source.mem_nhds (mem_chart_source _ _)))
    obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IM) i).mem_iff.mp h
    exact ⟨χ,hχ⟩
  choose χ hχ using hex
  let W (i : M) := interior {x | χ i x = 1}
  have hw : (univ : Set M) ⊆ ⋃ i, W i := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (χ x).eventuallyEq_one⟩
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover W (fun _ => isOpen_interior) hw
  let R : Set (M × N) := ⋂ i ∈ s,
    ((tsupport (χ i))ᶜ ×ˢ univ ∪ univ ×ˢ U i)
  have ho : IsOpen R := isOpen_biInter_finset fun i _ =>
    (((isClosed_tsupport _).isOpen_compl).prod isOpen_univ).union
      (isOpen_univ.prod (chartAt F (u i)).open_source)
  have hR (x : M) : (x,u x) ∈ R := by
    refine mem_iInter₂.mpr fun i _ => ?_
    by_cases hx : x ∈ tsupport (χ i)
    · exact Or.inr ⟨trivial,(hχ i hx).2⟩
    · exact Or.inl ⟨hx,trivial⟩
  have smooth (t : Finset M) (ht : t ⊆ s) :
      ∃ g : M → N, Continuous g ∧ (∀ x, f (g x) = x) ∧ (∀ x, (x,g x) ∈ R) ∧ ∀ x,
        x ∈ (⋃ i ∈ t, W i) → ContMDiffAt IM JN ∞ g x := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨u,hu,hs,hR,fun x hx => by simp at hx⟩
    | @insert i t _ ih =>
      obtain ⟨g,hg,hgs,hgR,hg'⟩ := ih (Finset.subset_insert _ _ |>.trans ht)
      have hi := ht (Finset.mem_insert_self i t)
      have hb : ∀ x ∈ tsupport (χ i), g x ∈ U i := by
        intro x hx
        rcases mem_iInter₂.mp (hgR x) i hi with hn|hy
        · exact (hn.1 hx).elim
        · exact hy.2
      obtain ⟨G,hG,hGs,hGR,hG'⟩ :=
        patch_section hf (a i) hg hgs (χ i) (fun _ h => (hχ i h).1) (u i) hb ho hgR
      refine ⟨G,hG,hGs,hGR,fun x h => hG' x ?_⟩
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp h
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inl (mem_interior_iff_mem_nhds.mp hx)
      · exact Or.inr (hg' x (mem_iUnion₂.mpr ⟨j,hj,hx⟩))
  obtain ⟨g,_,hg,_,hsm⟩ := smooth s (Finset.Subset.refl _)
  exact ⟨g, fun x => hsm x (hs' (mem_univ x)),hg⟩

end NonlinearBKNMorphism.Bochner.Smoothing
