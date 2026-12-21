import Mathlib

/-!
Gluing normalized primitives across a level set. These two compactness
arguments only use locality and uniqueness, so they apply to any condition
on germs of real functions. No contractibility of an open cover is needed.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace NonlinearBKNMorphism.Primitive
variable {X : Type*} [TopologicalSpace X]

/-- Unique local solutions along a compact set have a simultaneous
representative. Shrink to a finite family of closed neighborhoods before
selecting representatives, so only sets containing a given point can
affect the germ there. -/
theorem glue_compact [RegularSpace X] {K : Set X} (hk : IsCompact K)
    (P : (X → ℝ) → X → Prop)
    (congr : ∀ u v x, P u x → u =ᶠ[𝓝 x] v → P v x)
    (unique : ∀ u v x, x ∈ K → P u x → P v x → u =ᶠ[𝓝 x] v)
    (near : ∀ x ∈ K, ∃ u, ∀ᶠ y in 𝓝 x, P u y) :
    ∃ u, ∀ x ∈ K, P u x := by
  classical
  choose u hu using fun x : K => near x x.property
  choose A hA hc hs using fun x : K =>
    exists_mem_nhds_isClosed_subset (show {y | P (u x) y} ∈ 𝓝 (x : X) from hu x)
  obtain ⟨t,ht⟩ := hk.elim_nhds_subcover_nhdsSet' (fun x hx => A ⟨x,hx⟩)
    (fun x hx => hA ⟨x,hx⟩)
  let B (y : X) := ∃ i ∈ t, y ∈ A i
  let v (y : X) := if h : B y then u h.choose y else 0
  refine ⟨v,fun x hx => congr _ _ _ (hu ⟨x,hx⟩).self_of_nhds ?_⟩
  have hb : ∀ᶠ y in 𝓝 x, B y :=
    (eventually_mem_set.mpr (mem_nhdsSet_iff_forall.mp ht x hx)).mono
      (fun _ hy => by obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy; exact ⟨i,hi,hy⟩)
  have h (i : K) : ∀ᶠ y in 𝓝 x, y ∈ A i → u ⟨x,hx⟩ y = u i y := by
    by_cases hi : x ∈ A i
    · exact (unique _ _ x hx (hu ⟨x,hx⟩).self_of_nhds (hs i hi)).mono fun _ he _ => he
    · exact ((hc i).isOpen_compl.eventually_mem hi).mono fun _ he hv => (he hv).elim
  have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ t, y ∈ A i → u ⟨x,hx⟩ y = u i y :=
    (eventually_all_finset t).mpr fun i _ => h i
  filter_upwards [hb,hall] with y hy hiy
  dsimp only [v]
  rw [dite_eq_left hy]
  exact hiy hy.choose hy.choose_spec.1 hy.choose_spec.2

variable [CompactSpace X] {f : X → ℝ}

/-- Sublevels fitting inside an open set still fit there after a small
change in height. -/
theorem open_sublevel (hf : Continuous f) {G : Set X} (hg : IsOpen G)
    {x : X} (hx : ∀ y, f y ≤ f x → y ∈ G) :
    ∀ᶠ z in 𝓝 x, ∀ y, f y ≤ f z → y ∈ G := by
  by_cases h : (Gᶜ).Nonempty
  · obtain ⟨w,hw,hmin⟩ := hg.isClosed_compl.isCompact.exists_isMinOn h hf.continuousOn
    have lt : f x < f w := lt_of_not_ge fun he => hw (hx w he)
    filter_upwards [hf.continuousAt.eventually (gt_mem_nhds lt)] with z hz y hy
    by_contra h'
    exact (not_lt.mpr (hmin (show y ∈ Gᶜ from h'))) (lt_of_le_of_lt hy hz)
  · exact Eventually.of_forall fun _ y _ => by
      by_contra h'
      exact h ⟨y,h'⟩

/-- Compact continuation. The union of all attainable sublevels carries
a canonical solution by uniqueness. Its complement, if nonempty, has a
lowest height, contradicting extension across that level. -/
theorem continue_compact (hf : Continuous f) (P : (X → ℝ) → X → Prop)
    (op : ∀ u, IsOpen {x | P u x})
    (congr : ∀ u v x, P u x → u =ᶠ[𝓝 x] v → P v x)
    (unique : ∀ u v x, (∀ y, f y ≤ f x → P u y) → (∀ y, f y ≤ f x → P v y) →
      u x = v x)
    (extend : ∀ u t, (∀ y, f y < t → P u y) → ∃ v, ∀ y, f y ≤ t → P v y) :
    ∃ u, ∀ x, P u x := by
  classical
  let goal (u : X → ℝ) (x : X) := ∀ y, f y ≤ f x → P u y
  let D := {x | ∃ u, goal u x}
  have stay (u : X → ℝ) (x : X) (h : goal u x) : ∀ᶠ y in 𝓝 x, goal u y :=
    open_sublevel hf (op u) h
  have ho : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨u,hu⟩
    exact (stay u x hu).mono fun _ h => ⟨u,h⟩
  let localF (x : X) := if h : x ∈ D then h.choose else (fun _ => (0 : ℝ))
  let F (x : X) := localF x x
  have hF (x : X) (hx : x ∈ D) : P F x := by
    obtain ⟨u,hu⟩ := hx
    refine congr u F x (hu x le_rfl) ?_
    filter_upwards [stay u x hu] with y hy
    have hy' : y ∈ D := ⟨u,hy⟩
    dsimp only [F,localF]
    rw [dite_eq_left hy']
    exact unique _ _ y hy hy'.choose_spec
  refine ⟨F,fun x => hF x ?_⟩
  by_contra h
  obtain ⟨w,hw,hmin⟩ := ho.isClosed_compl.isCompact.exists_isMinOn ⟨x,h⟩ hf.continuousOn
  obtain ⟨v,hv⟩ := extend F (f w) (fun y hy => hF y (by
    by_contra h'
    exact (not_lt.mpr (hmin (show y ∈ Dᶜ from h'))) hy))
  exact hw ⟨v,hv⟩

end NonlinearBKNMorphism.Primitive
