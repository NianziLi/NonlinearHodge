import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

/-- A nonvanishing continuous derivative on the interior has constant sign.
Continuity of the original function suffices at the endpoints. -/
private theorem strictOnGap {f : ℝ → ℝ} {x y : ℝ}
    (hf : ContinuousOn f (Icc x y)) (hd : ContinuousOn (deriv f) (Ioo x y))
    (hn : ∀ t ∈ Ioo x y, deriv f t ≠ 0) :
    StrictMonoOn f (Icc x y) ∨ StrictAntiOn f (Icc x y) := by
  by_cases h : ∀ t ∈ Ioo x y, 0 < deriv f t
  · exact Or.inl (strictMonoOn_of_deriv_pos (convex_Icc x y) hf (by rwa [interior_Icc]))
  obtain ⟨t,ht⟩ := not_forall.mp h
  obtain ⟨ht,h₀⟩ := not_imp.mp ht
  right
  apply strictAntiOn_of_deriv_neg (convex_Icc x y) hf
  rw [interior_Icc]
  intro u hu
  by_contra hu'
  obtain ⟨z,hz,he⟩ := isPreconnected_Ioo.intermediate_value ht hu hd
    (show (0:ℝ) ∈ Icc (deriv f t) (deriv f u) from ⟨le_of_not_gt h₀,le_of_not_gt hu'⟩)
  exact hn z hz he

/-- An analytic real function on a compact interval admits a finite
subdivision into closed intervals of strict monotonicity or constancy. -/
theorem analyticSubdivision {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : AnalyticOnNhd ℝ f (Icc a b)) :
    ∃ C : Set ℝ, C.Finite ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ Icc a b ∧
      ∀ x ∈ C, ∀ y ∈ C, x < y → Disjoint (Ioo x y) C →
        StrictMonoOn f (Icc x y) ∨ StrictAntiOn f (Icc x y) ∨
          ∃ k, ∀ t ∈ Icc x y, f t = k := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  rcases hf.deriv.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc with h | h
  · have hd := hf.differentiableOn.mono (interior_subset (s := Icc a b))
    have hm : MonotoneOn f (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      hf.continuousOn hd (fun _ ht => (show deriv f _ = 0 from h (interior_subset ht)).ge)
    have hn : AntitoneOn f (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      hf.continuousOn hd (fun _ ht => (show deriv f _ = 0 from h (interior_subset ht)).le)
    have hs : ({a,b} : Set ℝ) ⊆ Icc a b := insert_subset ha (singleton_subset_iff.mpr hb)
    refine ⟨{a,b},(finite_singleton b).insert a,by simp,by simp,hs,?_⟩
    intro x hx y hy _ _
    right
    right
    refine ⟨f a,fun t ht => ?_⟩
    have ht' : t ∈ Icc a b := Icc_subset_Icc (hs hx).1 (hs hy).2 ht
    exact le_antisymm (hn ha ht' ht'.1) (hm ha ht' ht'.1)
  · let Z := Icc a b \ {t | deriv f t ≠ 0}
    have hz : Z.Finite := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin h
    let C := insert a (insert b Z)
    have hs : C ⊆ Icc a b := insert_subset ha (insert_subset hb sdiff_subset)
    refine ⟨C,(hz.insert b).insert a,by simp [C],by simp [C],hs,?_⟩
    intro x hx y hy _ hxy
    have hc : Icc x y ⊆ Icc a b := Icc_subset_Icc (hs hx).1 (hs hy).2
    have ho : Ioo x y ⊆ Icc a b := Ioo_subset_Icc_self.trans hc
    have hn : ∀ t ∈ Ioo x y, deriv f t ≠ 0 := by
      intro t ht he
      have htz : t ∈ Z := ⟨ho ht,fun h => h he⟩
      exact disjoint_left.mp hxy ht (Or.inr (Or.inr htz))
    exact (strictOnGap (hf.continuousOn.mono hc) (hf.deriv.continuousOn.mono ho) hn).imp
      id Or.inl

end ComplexFiberBundle.Topology.Surfaces.DiskCuts

open Set Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

/-- The horizontal span of a curve monotone in its real part, in either
orientation, is the unordered closed interval of endpoint values. -/
theorem curve_proj {p : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b))
    (hmono : StrictMonoOn (fun t => (p t).re) (Icc a b) ∨
      StrictAntiOn (fun t => (p t).re) (Icc a b)) :
    (fun t => (p t).re) '' Icc a b = Set.uIcc (p a).re (p b).re := by
  have hr : ContinuousOn (fun t => (p t).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn hp
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  rcases hmono with h | h
  · exact (hr.image_Icc_of_monotoneOn hab.le h.monotoneOn).trans
      (uIcc_of_le (h ha hb hab).le).symm
  · exact (hr.image_Icc_of_antitoneOn hab.le h.antitoneOn).trans
      (uIcc_of_ge (h ha hb hab).le).symm

/-- A curve with strictly monotone horizontal coordinate is the graph of a
continuous function on every closed subinterval of its horizontal span.
Over the open slab its points lie on the open parameter arc. -/
theorem curve_as_graph {p : ℝ → ℂ} {a b u v : ℝ}
    (hp : ContinuousOn p (Icc a b))
    (hmono : StrictMonoOn (fun t => (p t).re) (Icc a b) ∨
      StrictAntiOn (fun t => (p t).re) (Icc a b))
    (hu : Icc u v ⊆ (fun t => (p t).re) '' Icc a b) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc u v) ∧
      (∀ x ∈ Icc u v, ∀ y : ℝ, (⟨x,y⟩ : ℂ) ∈ p '' Icc a b ↔ y = g x) ∧
      ∀ x ∈ Ioo u v, (⟨x,g x⟩ : ℂ) ∈ p '' Ioo a b := by
  let q := fun t => (p t).re
  let r := Function.invFunOn q (Icc a b)
  let g := fun x => (p (r x)).im
  have hq : ContinuousOn q (Icc a b) := Complex.continuous_re.comp_continuousOn hp
  have hi : Set.InjOn q (Icc a b) := hmono.elim (fun h => h.injOn) (fun h => h.injOn)
  have hr {x} (hx : x ∈ Icc u v) : r x ∈ Icc a b := Function.invFunOn_mem (hu hx)
  have he {x} (hx : x ∈ Icc u v) : q (r x) = x := Function.invFunOn_eq (hu hx)
  have hpoint {x} (hx : x ∈ Icc u v) : p (r x) = (⟨x,g x⟩ : ℂ) :=
    Complex.ext (he hx) rfl
  refine ⟨g,?_,?_,?_⟩
  · let R : Icc u v → Icc a b := fun x => ⟨r x.val,hr x.property⟩
    have H := (continuousOn_iff_continuous_domRestrict.mp hq).isClosedEmbedding hi.injective
    have hR : Continuous R := by
      apply H.isEmbedding.continuous_iff.mpr
      exact continuous_subtype_val.congr fun x => (he x.property).symm
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact Complex.continuous_im.comp ((continuousOn_iff_continuous_domRestrict.mp hp).comp hR)
  · intro x hx y
    constructor
    · rintro ⟨t,ht,ht'⟩
      have htx : q t = x := congrArg Complex.re ht'
      have eq : t = r x := hi ht (hr hx) (htx.trans (he hx).symm)
      exact (congrArg Complex.im ht').symm.trans (congrArg (fun s => (p s).im) eq)
    · rintro rfl
      exact ⟨r x,hr hx,hpoint hx⟩
  · intro x hx
    have hxc := Ioo_subset_Icc_self hx
    have hab : a ≤ b := (hr hxc).1.trans (hr hxc).2
    have hio : x ∈ interior (q '' Icc a b) :=
      interior_mono hu (by rwa [interior_Icc])
    have ho : x ∈ q '' Ioo a b := by
      rcases hmono with h | h
      · rw [hq.image_Icc_of_monotoneOn hab h.monotoneOn,interior_Icc] at hio
        rwa [hq.image_Ioo_of_strictMonoOn hab h]
      · rw [hq.image_Icc_of_antitoneOn hab h.antitoneOn,interior_Icc] at hio
        rwa [hq.image_Ioo_of_strictAntiOn hab h]
    obtain ⟨t,ht,ht'⟩ := ho
    have eq : t = r x := hi (Ioo_subset_Icc_self ht) (hr hxc) (ht'.trans (he hxc).symm)
    exact ⟨r x,eq ▸ ht,hpoint hxc⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

/-- The strict order of disjoint graphs on an open interval cannot change.
At the endpoints the same order holds weakly. -/
theorem verticalGraphOrder {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    (f : ι → ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hne : ∀ t ∈ Ioo a b, Function.Injective (fun i => f i t)) :
    ∃ p : Fin (Fintype.card ι) ≃ ι,
      (∀ t ∈ Ioo a b, StrictMono (fun i => f (p i) t)) ∧
      (∀ t ∈ Icc a b, Monotone (fun i => f (p i) t)) := by
  classical
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr hab
  let e := (Fintype.equivFin ι).symm
  let g := fun i => f (e i) m
  let p := (Tuple.sort g).trans e
  have hm' : StrictMono (fun i => f (p i) m) :=
    (Tuple.monotone_sort g).strictMono_of_injective ((hne m hm).comp p.injective)
  have horder (t) (ht : t ∈ Ioo a b) : StrictMono (fun i => f (p i) t) := by
    intro i j hij
    by_contra! he
    obtain ⟨z,hz,heq⟩ := isPreconnected_Ioo.intermediate_value₂ hm ht
      ((hf (p i)).mono Ioo_subset_Icc_self) ((hf (p j)).mono Ioo_subset_Icc_self)
      (hm' hij).le he
    exact hij.ne (p.injective ((hne z hz) heq))
  refine ⟨p,horder,?_⟩
  intro t ht i j hij
  rw [← closure_Ioo hab.ne] at hf ht
  exact le_on_closure (fun z hz => (horder z hz).monotone hij) (hf _) (hf _) ht

variable {ι : Type*} [LinearOrder ι] [Finite ι] {f : ι → ℝ} {i j : ι} {z : ℝ}

private theorem adjacent_of_lt (hij : i < j) (hz : z ∈ Icc (f i) (f j)) :
    ∃ l r : ι, (l < r ∧ ∀ k, k ≤ l ∨ r ≤ k) ∧ z ∈ Icc (f l) (f r) := by
  let A := {k : ι | k < j ∧ f k ≤ z}
  obtain ⟨l,hl,hm⟩ := (Set.toFinite A).exists_maximal ⟨i,hij,hz.1⟩
  obtain ⟨r,hr,hn⟩ := (Set.toFinite (Ioi l)).exists_minimal ⟨j,hl.1⟩
  change l < r at hr
  have hrj : r ≤ j := le_of_not_gt fun h => h.not_ge (hn hl.1 h.le)
  refine ⟨l,r,⟨hr,fun k => ?_⟩,hl.2,?_⟩
  · exact or_iff_not_imp_left.mpr fun h => le_of_not_gt fun h' =>
      h'.not_ge (hn (lt_of_not_ge h) h'.le)
  · rcases hrj.eq_or_lt with rfl | h
    · exact hz.2
    · exact le_of_not_gt fun h' => hr.not_ge (hm ⟨h,h'.le⟩ hr.le)

/-- Consecutive closed vertical bands cover even where several endpoint
values coincide, provided two distinct indices bracket the given height. -/
theorem adjacent_Icc (hf : Monotone f) (hne : i ≠ j) (hz : z ∈ Icc (f i) (f j)) :
    ∃ l r : ι, (l < r ∧ ∀ k, k ≤ l ∨ r ≤ k) ∧ z ∈ Icc (f l) (f r) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact adjacent_of_lt h hz
  · exact adjacent_of_lt h ⟨(hf h.le).trans hz.1,hz.2.trans (hf h.le)⟩

/-- Away from the graph values the bracketing can be taken strict. -/
theorem adjacent_Ioo (hf : Monotone f) (hz : z ∈ Icc (f i) (f j))
    (hne : ∀ k, z ≠ f k) :
    ∃ l r : ι, (l < r ∧ ∀ k, k ≤ l ∨ r ≤ k) ∧ z ∈ Ioo (f l) (f r) := by
  have hij : i ≠ j := by
    rintro rfl
    exact hne i (le_antisymm hz.2 hz.1)
  obtain ⟨l,r,h,hz'⟩ := adjacent_Icc hf hij hz
  exact ⟨l,r,h,lt_of_le_of_ne hz'.1 (hne l).symm,lt_of_le_of_ne hz'.2 (hne r)⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
