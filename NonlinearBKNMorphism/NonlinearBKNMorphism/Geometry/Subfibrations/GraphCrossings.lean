import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Topology.Order.IntermediateValue

/-!
# A finite partition by crossings of real analytic graphs

Off a finite exceptional set, equality of any two graphs at one point
forces equality on the entire closed interval. Comparisons with the
exceptional points separate the remaining open intervals. Keeping the
exceptional points as singleton cells also handles coincident graphs
and a degenerate domain.
-/

open Set Filter
open scoped Topology

namespace NonlinearBKNMorphism.Subexamples.MultiSection

variable {ι : Type*} {a b : ℝ}

private theorem finite_cuts [Finite ι] (g : ι → ℝ → ℝ) (ha : a ≤ b)
    (h : ∀ i, AnalyticOnNhd ℝ (g i) (Icc a b)) :
    ∃ S : Set ℝ, S.Finite ∧ a ∈ S ∧ b ∈ S ∧
      ∀ x ∈ Icc a b, x ∉ S → ∀ i j, g i x = g j x → EqOn (g i) (g j) (Icc a b) := by
  let good := {x : ℝ | x ∉ ({a,b} : Set ℝ) ∧
    ∀ i j, g i x = g j x → EqOn (g i) (g j) (Icc a b)}
  have hc : good ∈ codiscreteWithin (Icc a b) := by
    have hp : ∀ᶠ x in codiscreteWithin (Icc a b), ∀ i j,
        g i x = g j x → EqOn (g i) (g j) (Icc a b) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      rcases (h i).eqOn_or_eventually_ne_of_preconnected (h j) isPreconnected_Icc with e | e
      · exact Eventually.of_forall fun _ _ => e
      · exact e.mono fun _ hx he => (hx he).elim
    exact inter_mem (compl_finite_mem_codiscreteWithin (finite_singleton b |>.insert a)) hp
  refine ⟨Icc a b \ good, isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hc,
    ⟨⟨le_rfl, ha⟩, fun h => h.1 (by simp)⟩, ⟨⟨ha, le_rfl⟩, fun h => h.1 (by simp)⟩, ?_⟩
  intro x hx hn
  have hg : x ∈ good := by
    by_contra h'
    exact hn ⟨hx, h'⟩
  exact hg.2

private def side (S : Set ℝ) (x : ℝ) : S → Prop × Prop :=
  fun t => (t.val < x, x < t.val)

private def cell (a b : ℝ) (S : Set ℝ) (s : S → Prop × Prop) : Set ℝ :=
  {x ∈ Icc a b | side S x = s}

variable {S : Set ℝ} {s : S → Prop × Prop}

private theorem cell_convex : Convex ℝ (cell a b S s) := by
  refine convex_iff_ordConnected.mpr ⟨?_⟩
  intro x hx y hy z hz
  refine ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, Eq.trans ?_ hx.2⟩
  funext t
  have ht := congrFun (hx.2.trans hy.2.symm) t
  have hl : t.val < x ↔ t.val < y := Iff.of_eq (congrArg Prod.fst ht)
  have hr : x < t.val ↔ y < t.val := Iff.of_eq (congrArg Prod.snd ht)
  apply Prod.ext
  · exact propext ⟨fun h => hl.mpr (lt_of_lt_of_le h hz.2), fun h => lt_of_lt_of_le h hz.1⟩
  · exact propext ⟨fun h => lt_of_le_of_lt hz.1 h, fun h => lt_of_le_of_lt hz.2 (hr.mp h)⟩

private theorem cell_single {x : ℝ} (hx : x ∈ cell a b S s) (ht : x ∈ S) :
    (cell a b S s).Subsingleton := by
  have he (y : ℝ) (hy : y ∈ cell a b S s) : y = x := by
    have h := congrFun (hy.2.trans hx.2.symm) ⟨x, ht⟩
    have hl : x < y ↔ x < x := Iff.of_eq (congrArg Prod.fst h)
    have hr : y < x ↔ x < x := Iff.of_eq (congrArg Prod.snd h)
    exact le_antisymm (le_of_not_gt fun h' => (hl.mp h').false)
      (le_of_not_gt fun h' => (hr.mp h').false)
  exact fun y hy z hz => (he y hy).trans (he z hz).symm

private theorem cell_open (hS : S.Finite) (ha : a ∈ S) (hb : b ∈ S)
    (hn : ∀ x ∈ cell a b S s, x ∉ S) : IsOpen (cell a b S s) := by
  let : Finite S := hS.to_subtype
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h₁ : a < x := hx.1.1.lt_of_ne (fun e => hn x hx (e ▸ ha))
  have h₂ : x < b := hx.1.2.lt_of_ne (fun e => hn x hx (e.symm ▸ hb))
  have he : ∀ᶠ y in 𝓝 x, ∀ t : S, side S y t = side S x t := by
    apply eventually_all.mpr
    intro t
    rcases lt_or_gt_of_ne (show x ≠ t.val from fun e => hn x hx (e.symm ▸ t.property)) with h | h
    · filter_upwards [Iio_mem_nhds h] with y hy
      have h' : y < t.val := hy
      simp [side, h, h.not_gt, h', h'.not_gt]
    · filter_upwards [Ioi_mem_nhds h] with y hy
      have h' : t.val < y := hy
      simp [side, h, h.not_gt, h', h'.not_gt]
  filter_upwards [Ioo_mem_nhds h₁ h₂, he] with y hy h'
  exact ⟨Ioo_subset_Icc_self hy, (funext h').trans hx.2⟩

/-- There is a fixed strict order of the graphs on each open interval
or singleton in a finite disjoint partition of the closed interval. -/
theorem split_analytic_order [Finite ι] (g : ι → ℝ → ℝ) (ha : a ≤ b)
    (h : ∀ i, AnalyticOnNhd ℝ (g i) (Icc a b)) :
    ∃ (n : ℕ) (I : Fin n → Set ℝ), (⋃ i, I i) = Icc a b ∧
      Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      ∀ i, ((IsOpen (I i) ∧ Convex ℝ (I i)) ∨ (I i).Subsingleton) ∧
        ∀ j k, ∀ x ∈ I i, ∀ y ∈ I i, (g j x < g k x ↔ g j y < g k y) := by
  classical
  obtain ⟨S, hS, haS, hbS, hgood⟩ := finite_cuts g ha h
  let : Fintype S := hS.fintype
  let T := side S '' Icc a b
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  let I := fun i => cell a b S (e.symm i).val
  refine ⟨n, I, ?_, ?_, ?_⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.1
    · intro hx
      let t : T := ⟨side S x, mem_image_of_mem _ hx⟩
      refine ⟨e t, hx, ?_⟩
      rw [e.symm_apply_apply]
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    exact hij (e.symm.injective (Subtype.ext (hx.2.symm.trans hy.2)))
  · intro i
    by_cases hs : (I i).Subsingleton
    · refine ⟨Or.inr hs, ?_⟩
      intro j k x hx y hy
      rw [hs hx hy]
    have hn : ∀ x ∈ I i, x ∉ S := fun _ hx ht => hs (cell_single hx ht)
    have hv : Convex ℝ (I i) := cell_convex
    have ht : I i ⊆ Icc a b := fun _ hx => hx.1
    refine ⟨Or.inl ⟨cell_open hS haS hbS hn, hv⟩, ?_⟩
    intro j k
    have hp : IsPreconnected (I i) := isPreconnected_iff_ordConnected.mpr hv.ordConnected
    have hc (l : ι) : ContinuousOn (g l) (I i) := (h l).continuousOn.mono ht
    have he (x : ℝ) (hx : x ∈ I i) (y : ℝ) (hy : y ∈ I i)
        (hlt : g j x < g k x) : g j y < g k y := by
      by_contra! hle
      obtain ⟨z, hz, huz⟩ := hp.intermediate_value₂ hx hy (hc j) (hc k) hlt.le hle
      exact hlt.ne (hgood z (ht hz) (hn z hz) j k huz (ht hx))
    exact fun x hx y hy => ⟨he x hx y hy, he y hy x hx⟩

end NonlinearBKNMorphism.Subexamples.MultiSection
