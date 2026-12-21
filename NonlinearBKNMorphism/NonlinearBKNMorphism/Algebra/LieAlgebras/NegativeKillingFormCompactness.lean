import NonlinearBKNMorphism.Algebra.LieTheory.RealFormDifferentialExtension
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

namespace NzLean.Algebra.NegativeKillingFormCompactness

noncomputable section

open Filter Set ChartedSpace IsManifold Asymptotics
open scoped Manifold ContDiff Topology
open NzLean.Algebra.RealFormDifferentialExtension

/-
Li–Sheng, arXiv 2602.13838v3, Associated bundles, Definition 2.34,
line 1051. This is the compactness step for the integration of a
prescribed compact real form in `CompactFormProductRetraction`.

We use the identity-chart tangent bracket of RealFormDifferentialExtension.
We give a finite-product version of the variation argument. The invariant
function tr((Ad(g)-1)^2) has quadratic term B at the identity. Its small
superlevel neighborhoods play the role of metric balls. Varying two
increments and conjugating an intervening block rules out arbitrarily
long boundary products. Compactness follows by connectedness. The final
calculation compares the real and complex traces in a real-form basis.
-/

private lemma full_of_clopen {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {s : Set X} (ho : IsOpen s) (hc : IsClosed s)
    (hne : s.Nonempty) : s = univ := by
  have h : IsClopen s := by constructor <;> assumption
  exact h.eq_univ hne

private lemma compact_tube {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} (hs : IsCompact s) {y : Y}
    {P : X → Y → Prop}
    (h : ∀ x ∈ s, ∀ᶠ z : X × Y in 𝓝 (x, y), P z.1 z.2) :
    ∀ᶠ b in 𝓝 y, ∀ x ∈ s, P x b := by
  classical
  have hloc : ∀ x : s, ∃ u : Set X, IsOpen u ∧ (x : X) ∈ u ∧
      ∀ᶠ b in 𝓝 y, ∀ a ∈ u, P a b := by
    intro x
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (h x x.property)
    refine ⟨interior u, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu, ?_⟩
    filter_upwards [hv] with b hb
    intro a ha
    exact huv (show (a, b) ∈ u ×ˢ v from ⟨interior_subset ha, hb⟩)
  choose U hU hx hnear using hloc
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U hU (by
    intro x hxs
    exact mem_iUnion.mpr ⟨⟨x, hxs⟩, hx ⟨x, hxs⟩⟩)
  have hfin : ∀ᶠ b in 𝓝 y, ∀ i ∈ t, ∀ a ∈ U i, P a b := by
    clear ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      filter_upwards [hnear i, ih] with b hb hbt
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hb
      · exact hbt j hj
  filter_upwards [hfin] with b hb
  intro x hxs
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hxs)
  obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
  exact hb i hit x hxi

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma chart_hausdorff (E : Type*) [TopologicalSpace E] [T2Space E]
    (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [ChartedSpace E H] : T2Space H := by
  have hc : IsClosed ({1} : Set H) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    change x ≠ 1 at hx
    change ∀ᶠ y in 𝓝 x, y ≠ 1
    let e := chartAt E x
    have hs : x ∈ e.source := mem_chart_source E x
    by_cases h1 : (1 : H) ∈ e.source
    · have hne : e x ≠ e 1 := by
        intro h
        apply hx
        exact (e.left_inv hs).symm.trans ((congrArg e.symm h).trans (e.left_inv h1))
      have ho : IsOpen ({e 1} : Set E)ᶜ := isClosed_singleton.isOpen_compl
      have hh : ∀ᶠ y in 𝓝 (e x), y ≠ e 1 :=
        ho.mem_nhds (show e x ∈ ({e 1} : Set E)ᶜ from hne)
      have ht : Tendsto e (𝓝 x) (𝓝 (e x)) := e.continuousAt hs
      filter_upwards [ht.eventually hh] with y hy
      intro h
      exact hy (congrArg e h)
    · filter_upwards [e.open_source.mem_nhds hs] with y hy
      intro h
      exact h1 (h ▸ hy)
  constructor
  intro x y hxy
  have hn : x * y⁻¹ ≠ 1 := by
    intro h
    apply hxy
    calc
      x = x * y⁻¹ * y := by group
      _ = y := by rw [h, one_mul]
  have hd : ContinuousAt (fun p : H × H => p.1 * p.2⁻¹) (x, y) :=
    (continuous_fst.mul continuous_snd.inv).continuousAt
  have hmem : ∀ᶠ z in 𝓝 (x * y⁻¹), z ≠ 1 :=
    hc.isOpen_compl.mem_nhds (show x * y⁻¹ ∈ ({1} : Set H)ᶜ from hn)
  unfold ContinuousAt at hd
  have he := hd.eventually hmem
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp he
  have hdis : Disjoint u v := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact huv (show (z, z) ∈ u ×ˢ v from ⟨hz, hz'⟩) (mul_inv_cancel z)
  exact ⟨interior u, interior v, isOpen_interior, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hu, mem_interior_iff_mem_nhds.mpr hv,
    hdis.mono interior_subset interior_subset⟩

private lemma choose_level {C : Set G} (hc : IsCompact C)
    {f : G → ℝ} (hf : Continuous f)
    (hn : ∀ x ∈ C, x ≠ 1 → f x < 0)
    {U : Set G} (hu : U ∈ 𝓝 (1 : G)) :
    ∃ r : ℝ, r < 0 ∧ ∀ x ∈ C, r ≤ f x → x ∈ U := by
  classical
  have hs : IsCompact (C ∩ (interior U)ᶜ) :=
    hc.inter_right isOpen_interior.isClosed_compl
  by_cases he : (C ∩ (interior U)ᶜ).Nonempty
  · obtain ⟨p, hp, hmax⟩ := hs.exists_isMaxOn he hf.continuousOn
    have hp1 : p ≠ 1 := by
      intro h
      apply hp.2
      rw [h]
      exact mem_interior_iff_mem_nhds.mpr hu
    have hneg := hn p hp.1 hp1
    refine ⟨f p / 2, by linarith, ?_⟩
    intro x hx hfx
    by_contra hxu
    have hle : f x ≤ f p := hmax (show x ∈ C ∩ (interior U)ᶜ from
      ⟨hx, fun h => hxu (interior_subset h)⟩)
    linarith
  · refine ⟨-1, by linarith, ?_⟩
    intro x hx _
    by_contra hxu
    exact he ⟨x, hx, fun h => hxu (interior_subset h)⟩

private lemma invariant_core [T2Space G] [ConnectedSpace G]
    {C : Set G} (hc : IsCompact C) (hc1 : C ∈ 𝓝 (1 : G))
    {f : G → ℝ} (hf : Continuous f) (hf1 : f 1 = 0)
    (hneg : ∀ x ∈ C, x ≠ 1 → f x < 0)
    (hconj : ∀ g x : G, f (g * x * g⁻¹) = f x) :
    ∃ K : Set G, IsCompact K ∧ K ∈ 𝓝 (1 : G) ∧ K ⊆ C ∧
      (∀ g x : G, x ∈ K → g * x * g⁻¹ ∈ K) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f x < f y → y ∈ interior K) ∧
      (∀ U ∈ 𝓝 (1 : G), ∀ᶠ z in 𝓝 (1 : G), ∀ g : G, g * z * g⁻¹ ∈ U) := by
  obtain ⟨r, hr, hi⟩ := choose_level hc hf hneg
    (show interior C ∈ 𝓝 (1 : G) from
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hc1))
  let K := C ∩ {x | r ≤ f x}
  have hkc : IsCompact K := hc.inter_right (isClosed_le continuous_const hf)
  have hlev (t : ℝ) (x : G) (h : t < f x) :
      ∀ᶠ y in 𝓝 x, t ≤ f y := by
    have ht : Tendsto f (𝓝 x) (𝓝 (f x)) := hf.continuousAt
    have h' : ∀ᶠ y in 𝓝 x, t < f y := ht (Ioi_mem_nhds h)
    exact h'.mono fun _ hy => hy.le
  have hkn : K ∈ 𝓝 (1 : G) :=
    inter_mem hc1 (hlev r 1 (by rw [hf1]; exact hr))
  have hnormal : ∀ g x : G, x ∈ K → g * x * g⁻¹ ∈ K := by
    intro g x hx
    let a : G → G := fun h => h * x * h⁻¹
    have ha : Continuous a := (continuous_id.mul continuous_const).mul continuous_id.inv
    have ho : IsOpen (a ⁻¹' K) := by
      rw [isOpen_iff_mem_nhds]
      intro k hk
      change a k ∈ K at hk
      have ht : Tendsto a (𝓝 k) (𝓝 (a k)) := ha.continuousAt
      have hm : ∀ᶠ y in 𝓝 k, a y ∈ C :=
        ht (mem_interior_iff_mem_nhds.mp (hi (a k) hk.1 hk.2))
      filter_upwards [hm] with y hy
      refine ⟨hy, ?_⟩
      change r ≤ f (y * x * y⁻¹)
      rw [hconj]
      exact hx.2
    have hne : (a ⁻¹' K).Nonempty := by
      refine ⟨1, ?_⟩
      change (1 : G) * x * 1⁻¹ ∈ K
      simpa using hx
    have hall := full_of_clopen ho (hkc.isClosed.preimage ha) hne
    change g ∈ a ⁻¹' K
    rw [hall]
    exact mem_univ _
  refine ⟨K, hkc, hkn, fun _ hx => hx.1, hnormal, ?_, ?_⟩
  · intro x hx
    filter_upwards [isOpen_interior.mem_nhds (hi x hx.1 hx.2)] with y hy
    intro hxy
    exact mem_interior_iff_mem_nhds.mpr
      (inter_mem (mem_interior_iff_mem_nhds.mp hy)
        (hlev r y (lt_of_le_of_lt hx.2 hxy)))
  · intro U hU
    obtain ⟨t, ht, hcut⟩ := choose_level hc hf hneg hU
    filter_upwards [hkn, hlev t 1 (by rw [hf1]; exact ht)] with z hz hzt
    intro g
    exact hcut _ (hnormal g z hz).1 (by rw [hconj]; exact hzt)

/- The n-fold product of a compact neighborhood and the successive
partial products of a sequence of increments in it. -/
private def reach (K : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => {z | ∃ a ∈ reach K n, ∃ b ∈ K, z = a * b}

private def walkProd {K : Set G} (u : ℕ → K) : ℕ → G
  | 0 => 1
  | n + 1 => walkProd u n * (u n : G)

variable {K : Set G}

private lemma reach_step {n : ℕ} {a b : G}
    (ha : a ∈ reach K n) (hb : b ∈ K) : a * b ∈ reach K (n + 1) :=
  ⟨a, ha, b, hb, rfl⟩

private lemma reach_join {m n : ℕ} {a b : G}
    (ha : a ∈ reach K m) (hb : b ∈ reach K n) : a * b ∈ reach K (m + n) := by
  induction n generalizing b with
  | zero =>
    change b = 1 at hb
    rw [hb, mul_one]
    exact ha
  | succ n ih =>
    obtain ⟨c, hc, d, hd, rfl⟩ := hb
    rw [← mul_assoc]
    exact reach_step (ih hc) hd

private lemma reach_conj (hn : ∀ g x : G, x ∈ K → g * x * g⁻¹ ∈ K)
    (g : G) {n : ℕ} {a : G} (ha : a ∈ reach K n) :
    g * a * g⁻¹ ∈ reach K n := by
  induction n generalizing a with
  | zero =>
    change a = 1 at ha
    change g * a * g⁻¹ = 1
    simp [ha]
  | succ n ih =>
    obtain ⟨b, hb, c, hc, rfl⟩ := ha
    rw [show g * (b * c) * g⁻¹ = (g * b * g⁻¹) * (g * c * g⁻¹) by group]
    exact reach_step (ih hb) (hn g c hc)

private lemma interior_step {n : ℕ} {a b : G}
    (ha : a ∈ interior (reach K n)) (hb : b ∈ K) :
    a * b ∈ interior (reach K (n + 1)) := by
  rw [mem_interior_iff_mem_nhds] at ha ⊢
  have ht : Tendsto (fun z : G => z * b⁻¹) (𝓝 (a * b)) (𝓝 a) := by
    have h : ContinuousAt (fun z : G => z * b⁻¹) (a * b) :=
      continuousAt_id.mul continuousAt_const
    unfold ContinuousAt at h
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using h
  filter_upwards [ht ha] with z hz
  change z * b⁻¹ ∈ reach K n at hz
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using reach_step hz hb

private lemma interior_pair {a b : G} (ha : a ∈ interior K) (hb : b ∈ K) :
    a * b ∈ interior (reach K 2) := by
  have hsub : K ⊆ reach K 1 := by
    intro z hz
    exact ⟨1, rfl, z, hz, (one_mul z).symm⟩
  exact interior_step (interior_mono hsub ha) hb

private lemma interior_join {m n : ℕ} {a b : G}
    (ha : a ∈ reach K m) (hb : b ∈ interior (reach K n)) :
    a * b ∈ interior (reach K (m + n)) := by
  rw [mem_interior_iff_mem_nhds] at hb ⊢
  have ht : Tendsto (fun z : G => a⁻¹ * z) (𝓝 (a * b)) (𝓝 b) := by
    have h : ContinuousAt (fun z : G => a⁻¹ * z) (a * b) :=
      continuousAt_const.mul continuousAt_id
    unfold ContinuousAt at h
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using h
  filter_upwards [ht hb] with z hz
  change a⁻¹ * z ∈ reach K n at hz
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using reach_join ha hz

private lemma walkProd_mem (u : ℕ → K) (n : ℕ) : walkProd u n ∈ reach K n := by
  induction n with
  | zero => rfl
  | succ n ih => exact reach_step ih (u n).property

private lemma walkProd_continuous (K : Set G) (n : ℕ) :
    Continuous (fun u : ℕ → K => walkProd u n) := by
  induction n with
  | zero =>
    change Continuous (fun _ : ℕ → K => (1 : G))
    exact continuous_const
  | succ n ih =>
    have h : Continuous (fun u : ℕ → K => (u n : G)) :=
      continuous_subtype_val.comp (continuous_apply n)
    exact ih.mul h

private lemma walkProd_onto (h1 : (1 : G) ∈ K) {n : ℕ} {z : G}
    (hz : z ∈ reach K n) : ∃ u : ℕ → K, walkProd u n = z := by
  induction n generalizing z with
  | zero =>
    change z = 1 at hz
    subst z
    exact ⟨fun _ => ⟨1, h1⟩, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    obtain ⟨u, rfl⟩ := ih ha
    let w : ℕ → K := fun i => if i < n then u i else ⟨b, hb⟩
    have he (m : ℕ) (hm : m ≤ n) : walkProd w m = walkProd u m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hw : w m = u m := if_pos (show m < n from hm)
        change walkProd w m * (w m : G) = walkProd u m * (u m : G)
        rw [ih (Nat.le_of_succ_le hm), hw]
    have hw : w n = ⟨b, hb⟩ := if_neg (Nat.lt_irrefl n)
    refine ⟨w, ?_⟩
    change walkProd w n * (w n : G) = walkProd u n * b
    rw [he n le_rfl, hw]

private lemma interior_later (u : ℕ → K) {i j : ℕ} (hij : i ≤ j)
    (hi : walkProd u i ∈ interior (reach K i)) :
    walkProd u j ∈ interior (reach K j) := by
  have aux (k : ℕ) : walkProd u (i + k) ∈ interior (reach K (i + k)) := by
    induction k with
    | zero => exact hi
    | succ k ih => exact interior_step ih (u (i + k)).property
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact aux k

/- Compactness of the space of successive increments gives an infinite
sequence of boundary products whenever the group is noncompact. -/
private lemma boundary_path [T2Space G] [ConnectedSpace G]
    (hc : IsCompact K) (h1 : (1 : G) ∈ K) (hnc : ¬ CompactSpace G) :
    ∃ u : ℕ → K, ∀ n, walkProd u n ∉ interior (reach K n) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  by_contra h
  let O : ℕ → Set (ℕ → K) := fun n =>
    (fun u : ℕ → K => walkProd u n) ⁻¹' interior (reach K n)
  have hop (n : ℕ) : IsOpen (O n) :=
    isOpen_interior.preimage (walkProd_continuous K n)
  have hcov : (univ : Set (ℕ → K)) ⊆ ⋃ n, O n := by
    intro u _
    by_contra hu
    apply h
    refine ⟨u, ?_⟩
    intro n hn
    exact hu (mem_iUnion.mpr ⟨n, hn⟩)
  have hcu : IsCompact (univ : Set (ℕ → K)) := isCompact_univ
  obtain ⟨s, hs⟩ := hcu.elim_finite_subcover O hop hcov
  let N : ℕ := s.sup (fun n => n)
  have hopen : IsOpen (reach K N) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨u, rfl⟩ := walkProd_onto h1 hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hs (mem_univ u))
    obtain ⟨hns, hu⟩ := mem_iUnion.mp hn
    have hle : n ≤ N := Finset.le_sup (f := fun n : ℕ => n) hns
    exact mem_interior_iff_mem_nhds.mp (interior_later u hle hu)
  have he : reach K N = Set.range (fun u : ℕ → K => walkProd u N) := by
    apply Set.ext
    intro z
    constructor
    · exact walkProd_onto h1
    · rintro ⟨u, rfl⟩
      exact walkProd_mem u N
  have hcompact : IsCompact (reach K N) := by
    rw [he]
    exact isCompact_range (walkProd_continuous K N)
  let u : ℕ → K := fun _ => ⟨1, h1⟩
  have hall := full_of_clopen hopen hcompact.isClosed ⟨walkProd u N, walkProd_mem u N⟩
  rw [hall] at hcompact
  exact hnc ⟨hcompact⟩

private lemma intervening_block (hn : ∀ g x : G, x ∈ K → g * x * g⁻¹ ∈ K)
    (u : ℕ → K) (i k : ℕ) :
    (walkProd u i)⁻¹ * walkProd u (i + 1 + k) * (u i : G)⁻¹ ∈ reach K k := by
  induction k with
  | zero =>
    change (walkProd u i)⁻¹ * (walkProd u i * (u i : G)) * (u i : G)⁻¹ = 1
    group
  | succ k ih =>
    let a : G := u i
    let b : G := u (i + 1 + k)
    change (walkProd u i)⁻¹ * (walkProd u (i + 1 + k) * b) * a⁻¹ ∈ reach K (k + 1)
    rw [show (walkProd u i)⁻¹ * (walkProd u (i + 1 + k) * b) * a⁻¹ =
      ((walkProd u i)⁻¹ * walkProd u (i + 1 + k) * a⁻¹) * (a * b * a⁻¹) by group]
    exact reach_step ih (hn a b (u (i + 1 + k)).property)

private lemma splice_identity (p r a b g : G) :
    p * (g * (p⁻¹ * r * a⁻¹) * g⁻¹) *
      (g * a * g⁻¹ * (r⁻¹ * ((r * g * r⁻¹) * (p * g * p⁻¹)⁻¹) * (r⁻¹)⁻¹) * b) =
      r * b := by
  group

/- Two increments near the same limit are separated by a block.
Conjugating that block changes the endpoint by an arbitrarily small
amount, using compactness of the conjugacy orbit and the invariant
neighborhoods constructed above. -/
private lemma compact_of_variations [T2Space G] [ConnectedSpace G]
    (hc : IsCompact K) (h1 : (1 : G) ∈ K)
    (hn : ∀ g x : G, x ∈ K → g * x * g⁻¹ ∈ K)
    (hseq : ∀ u : ℕ → G, (∀ n, u n ∈ K) →
      ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x))
    (hs : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ z in 𝓝 (1 : G), ∀ g : G, g * z * g⁻¹ ∈ U)
    (hv : ∀ x ∈ K, ∃ g ∈ K, g * x * g⁻¹ * x ∈ interior (reach K 2)) :
    CompactSpace G := by
  by_contra hnc
  obtain ⟨u, hu⟩ := boundary_path hc h1 hnc
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    hseq (fun n => (u n : G)) (fun n => (u n).property)
  obtain ⟨g, hg, hgood⟩ := hv x hx
  let b : ℕ → G := fun n => walkProd u n * g * (walkProd u n)⁻¹
  obtain ⟨z, _, ψ, hψ, hz⟩ := hseq (fun n => b (φ n))
    (fun n => hn (walkProd u (φ n)) g hg)
  let i : ℕ → ℕ := fun n => φ (ψ n)
  let j : ℕ → ℕ := fun n => i (n + 1)
  have hplus : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    (show StrictMono (fun n : ℕ => n + 1) from
      fun _ _ h => Nat.succ_lt_succ h).tendsto_atTop
  have hai : Tendsto (fun n => (u (i n) : G)) atTop (𝓝 x) :=
    hlim.comp hψ.tendsto_atTop
  have haj : Tendsto (fun n => (u (j n) : G)) atTop (𝓝 x) := hai.comp hplus
  have hbi : Tendsto (fun n => b (i n)) atTop (𝓝 z) := hz
  have hbj : Tendsto (fun n => b (j n)) atTop (𝓝 z) := hbi.comp hplus
  have he : Tendsto (fun n => b (j n) * (b (i n))⁻¹) atTop (𝓝 1) := by
    simpa only [mul_inv_cancel] using hbj.mul hbi.inv
  let d : ℕ → G := fun n => (walkProd u (j n))⁻¹ *
    (b (j n) * (b (i n))⁻¹) * ((walkProd u (j n))⁻¹)⁻¹
  have hd : Tendsto d atTop (𝓝 1) := by
    intro U hU
    change ∀ᶠ n in atTop, d n ∈ U
    filter_upwards [he.eventually (hs U hU)] with n h
    exact h ((walkProd u (j n))⁻¹)
  have hg0 : Tendsto (fun _ : ℕ => g) atTop (𝓝 g) := tendsto_const_nhds
  have ht : Tendsto (fun n => g * (u (i n) : G) * g⁻¹ * d n * (u (j n) : G))
      atTop (𝓝 (g * x * g⁻¹ * x)) := by
    simpa only [mul_one] using (((hg0.mul hai).mul hg0.inv).mul hd).mul haj
  have hhit : ∀ᶠ n in atTop,
      g * (u (i n) : G) * g⁻¹ * d n * (u (j n) : G) ∈ interior (reach K 2) :=
    ht.eventually (isOpen_interior.mem_nhds hgood)
  obtain ⟨n, hhitn⟩ := hhit.exists
  have hij : i n + 1 ≤ j n := hφ (hψ (Nat.lt_succ_self n))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  have hgap := intervening_block hn u (i n) k
  rw [← hk] at hgap
  have hfirst := reach_join (walkProd_mem u (i n)) (reach_conj hn g hgap)
  have hlast := interior_join hfirst hhitn
  have hidx : i n + k + 2 = j n + 1 := by
    rw [hk, Nat.add_right_comm (i n) 1 k]
  rw [hidx] at hlast
  apply hu (j n + 1)
  change walkProd u (j n) * (u (j n) : G) ∈ interior (reach K (j n + 1))
  rw [← splice_identity (walkProd u (i n)) (walkProd u (j n))
    (u (i n) : G) (u (j n) : G) g]
  exact hlast

end TopologicalGroup

private abbrev EndR (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E

private def opTrace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : EndR E →L[ℝ] ℝ := by
  let t : EndR E →ₗ[ℝ] ℝ :=
    { toFun := fun a => LinearMap.trace ℝ E a.toLinearMap
      map_add' := fun a b => map_add (LinearMap.trace ℝ E) a.toLinearMap b.toLinearMap
      map_smul' := fun r a => map_smul (LinearMap.trace ℝ E) r a.toLinearMap }
  exact t.toContinuousLinearMap

section TraceGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private lemma trace_cycle (a b : EndR E) :
    opTrace E (a * b) = opTrace E (b * a) := by
  change LinearMap.trace ℝ E (a.toLinearMap * b.toLinearMap) =
    LinearMap.trace ℝ E (b.toLinearMap * a.toLinearMap)
  apply LinearMap.trace_mul_comm

private def score (a : EndR E) : ℝ := opTrace E ((a - 1) * (a - 1))

private def normalForm (D : E →L[ℝ] EndR E) (a : EndR E) : E →ₗ[ℝ] ℝ where
  toFun v := opTrace E ((a - 1) * a * D v)
  map_add' := by
    intro u v
    rw [map_add, mul_add, map_add]
  map_smul' := by
    intro r v
    simp only [map_smul, mul_smul_comm, RingHom.id_apply]

private lemma product_difference (a b : EndR E) :
    (a - 1) * a - (b - 1) * b = (a - b) * a + (b - 1) * (a - b) := by
  simp only [sub_mul, mul_sub, one_mul]
  abel

private def scaledError (M : E → EndR E) (D : E →L[ℝ] EndR E)
    (p : E × E) : EndR E :=
  ‖p.1 - p.2‖⁻¹ • (M p.1 - M p.2 - D (p.1 - p.2))

private lemma scaledError_continuous (M : E → EndR E) (D : E →L[ℝ] EndR E)
    (c : E) (hd : HasStrictFDerivAt M D c) :
    ContinuousAt (scaledError M D) (c, c) := by
  have herr : scaledError M D (c, c) = 0 := by simp [scaledError]
  have hl : (fun p : E × E => M p.1 - M p.2 - D (p.1 - p.2))
      =o[𝓝 (c, c)] (fun p : E × E => p.1 - p.2) := hd.isLittleO
  unfold ContinuousAt
  rw [herr]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hl.def (half_pos hε)] with p hp
  rw [dist_zero_right]
  dsimp only [scaledError]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  by_cases hz : p.1 - p.2 = 0
  · simpa [hz] using hε
  have hr := norm_pos_iff.mpr hz
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_lt_iff₀ hr).mpr (lt_of_le_of_lt hp
    (mul_lt_mul_of_pos_right (half_lt_self hε) hr))

/- The strict differential controls all secants with both endpoints
near the identity. Compactness of the unit sphere makes the negativity
uniform in the direction of the secant. -/
private lemma negative_secants (M : E → EndR E) (D : E →L[ℝ] EndR E)
    (c : E) (h0 : M c = 1) (hd : HasStrictFDerivAt M D c)
    (hn : ∀ v : E, v ≠ 0 → opTrace E (D v * D v) < 0) :
    ∀ᶠ p : E × E in 𝓝 (c, c), p.1 ≠ p.2 →
      opTrace E ((M p.1 - M p.2) * (M p.1 - M p.2)) < 0 ∧
      normalForm D (M p.1) ≠ normalForm D (M p.2) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let err := scaledError M D
  have herr : err (c, c) = 0 := by simp [err, scaledError]
  have he : ContinuousAt err (c, c) := scaledError_continuous M D c hd
  let δ : E × E × E → EndR E := fun z => D z.1 + err z.2
  let F : E × E × E → ℝ := fun z => opTrace E (δ z * δ z)
  let J : E × E × E → ℝ := fun z =>
    opTrace E ((δ z * M z.2.1 + (M z.2.2 - 1) * δ z) * D z.1)
  have hgood : ∀ᶠ p : E × E in 𝓝 (c, c),
      ∀ u ∈ Metric.sphere (0 : E) 1, F (u, p) < 0 ∧ J (u, p) < 0 := by
    apply compact_tube (isCompact_sphere (0 : E) 1)
    intro u hu
    have hu1 : ‖u‖ = 1 := by
      simpa only [dist_zero_right] using (show dist u (0 : E) = 1 from hu)
    have hu0 : u ≠ 0 := by
      intro h
      simp [h] at hu1
    have hD : ContinuousAt (fun z : E × E × E => D z.1) (u, c, c) :=
      (D.continuous.comp continuous_fst).continuousAt
    have he' : ContinuousAt (fun z : E × E × E => err z.2) (u, c, c) := by
      have hp : ContinuousAt (fun z : E × E × E => z.2) (u, c, c) :=
        continuousAt_snd
      unfold ContinuousAt at he hp ⊢
      exact he.comp hp
    have hδ : ContinuousAt δ (u, c, c) := hD.add he'
    have hm := hd.hasFDerivAt.continuousAt
    have hm1 : ContinuousAt (fun z : E × E × E => M z.2.1) (u, c, c) :=
      hm.comp (continuous_fst.comp continuous_snd).continuousAt
    have hm2 : ContinuousAt (fun z : E × E × E => M z.2.2) (u, c, c) :=
      hm.comp (continuous_snd.comp continuous_snd).continuousAt
    have hF : ContinuousAt F (u, c, c) :=
      (opTrace E).continuous.continuousAt.comp (hδ.mul hδ)
    have hJ : ContinuousAt J (u, c, c) :=
      (opTrace E).continuous.continuousAt.comp
        (((hδ.mul hm1).add ((hm2.sub continuousAt_const).mul hδ)).mul hD)
    have hF0 : F (u, c, c) < 0 := by
      simpa only [F, δ, herr, add_zero] using hn u hu0
    have hJ0 : J (u, c, c) < 0 := by
      simpa only [J, δ, herr, h0, add_zero, mul_one, sub_self, zero_mul] using hn u hu0
    unfold ContinuousAt at hF hJ
    have hFe : ∀ᶠ z : E × E × E in 𝓝 (u, c, c), F z < 0 :=
      hF (Iio_mem_nhds hF0)
    have hJe : ∀ᶠ z : E × E × E in 𝓝 (u, c, c), J z < 0 :=
      hJ (Iio_mem_nhds hJ0)
    filter_upwards [hFe, hJe] with z hz hz'
    exact ⟨hz, hz'⟩
  filter_upwards [hgood] with p hp
  intro hne
  let r := ‖p.1 - p.2‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u := r⁻¹ • (p.1 - p.2)
  have hu : u ∈ Metric.sphere (0 : E) 1 := by
    change dist (r⁻¹ • (p.1 - p.2)) (0 : E) = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    exact inv_mul_cancel₀ hr.ne'
  obtain ⟨hF, hJ⟩ := hp u hu
  let B := δ (u, p)
  have heq : M p.1 - M p.2 = r • B := by
    change _ = r • (D (r⁻¹ • (p.1 - p.2)) +
      r⁻¹ • (M p.1 - M p.2 - D (p.1 - p.2)))
    rw [map_smul, ← smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  constructor
  · rw [heq, smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
    exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hr hF)
  · intro h
    have hlt : normalForm D (M p.1) u - normalForm D (M p.2) u < 0 := by
      change opTrace E ((M p.1 - 1) * M p.1 * D u) -
        opTrace E ((M p.2 - 1) * M p.2 * D u) < 0
      rw [← map_sub, ← sub_mul, product_difference, heq, smul_mul_assoc,
        mul_smul_comm, ← smul_add, smul_mul_assoc, map_smul]
      exact mul_neg_of_pos_of_neg hr hJ
    rw [h, sub_self] at hlt
    exact (lt_irrefl (0 : ℝ)) hlt

private lemma trace_derivative {f : ℝ → EndR E} {a : EndR E}
    (h : HasDerivAt f a 0) :
    HasDerivAt (fun t => opTrace E (f t)) (opTrace E a) 0 :=
  (opTrace E).hasFDerivAt.comp_hasDerivAt 0 h

private lemma rising {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have ht : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
    (hasDerivAt_iff_tendsto_slope.mp h).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (Ioi_mem_nhds ha)] with t hpt hp
  change 0 < t at hpt
  change 0 < (t - 0)⁻¹ * (f t - f 0) at hp
  rw [sub_zero] at hp
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hpt).le
    (sub_nonpos.mpr (le_of_not_gt hn)))) hp

private lemma positive_ray {L M : E →ₗ[ℝ] ℝ} {v : E} (hv : L v = 1)
    (h : ∀ w, L w < 0 → ¬ 0 < M w) :
    0 ≤ M v ∧ ∀ w, M w = M v * L w := by
  constructor
  · have hh := h (-v) (by rw [map_neg, hv]; linarith)
    rw [map_neg] at hh
    linarith
  · intro w
    by_contra hn
    let u := w - L w • v
    have hu : L u = 0 := by simp [u, hv]
    have hmu : M u ≠ 0 := by
      dsimp only [u]
      rw [map_sub, map_smul, smul_eq_mul, mul_comm (L w)]
      exact sub_ne_zero.mpr hn
    let t := (M v + 1) / M u
    apply h (t • u - v)
    · rw [map_sub, map_smul, hu, smul_zero, hv]
      linarith
    · rw [map_sub, map_smul, smul_eq_mul]
      dsimp only [t]
      rw [div_mul_cancel₀ _ hmu]
      linarith

private lemma bounded_scale {G : Type*} [Group G] (f : G → ℝ)
    (hf : f 1 = 1) (hb : BddAbove (Set.range f)) {r : ℝ} (hr : 0 ≤ r)
    (h : G) (he : ∀ g, f (g * h) = r * f g) : r = 1 := by
  let m := sSup (Set.range f)
  have hm (g : G) : f g ≤ m := le_csSup hb ⟨g, rfl⟩
  have hp : 0 < m := lt_of_lt_of_le (by rw [hf]; exact zero_lt_one) (hm 1)
  have h1 : m ≤ r * m := by
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨g, rfl⟩
    calc
      f g = f (g * h⁻¹ * h) := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = r * f (g * h⁻¹) := he _
      _ ≤ r * m := mul_le_mul_of_nonneg_left (hm _) hr
  have hrp : 0 < r := by
    rcases hr.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul] at h1
      exact (not_le.mpr hp h1).elim
    · exact hpos
  have h2 : m ≤ m / r := by
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨g, rfl⟩
    apply (le_div_iff₀ hrp).mpr
    rw [mul_comm, ← he]
    exact hm _
  have h3 : r * m ≤ m := by
    rw [mul_comm]
    exact (le_div_iff₀ hrp).mp h2
  have h4 : (r - 1) * m = 0 := by
    rw [sub_mul, one_mul, le_antisymm h3 h1, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hp.ne')

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma score_conjugate (A : G →* EndR E) (g x : G) :
    score (A (g * x * g⁻¹)) = score (A x) := by
  let P := A g
  let Q := A g⁻¹
  let X := A x
  have hp : P * Q = 1 := by
    change A g * A g⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  have hq : Q * P = 1 := by
    change A g⁻¹ * A g = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  have hdiff : P * X * Q - 1 = P * (X - 1) * Q := by
    rw [mul_sub, mul_one, sub_mul, hp]
  have hsq : (P * X * Q - 1) * (P * X * Q - 1) =
      P * ((X - 1) * (X - 1)) * Q := by
    rw [hdiff]
    calc
      _ = P * (X - 1) * (Q * P) * (X - 1) * Q := by simp only [mul_assoc]
      _ = _ := by rw [hq, mul_one, mul_assoc P (X - 1) (X - 1)]
  rw [map_mul, map_mul]
  change opTrace E ((P * X * Q - 1) * (P * X * Q - 1)) =
    opTrace E ((X - 1) * (X - 1))
  rw [hsq, mul_assoc, trace_cycle, mul_assoc, hq, mul_one]

private lemma right_variation (A : G →* EndR E) (D : E →L[ℝ] EndR E)
    (x : G) {v : E} {p : ℝ → G} (h0 : p 0 = 1)
    (hd : HasDerivAt (fun t => A (p t)) (D v) 0) :
    HasDerivAt (fun t => score (A (x * p t)))
      (normalForm D (A x) v + normalForm D (A x) v) 0 := by
  have hf : HasDerivAt (fun t => A x * A (p t) - 1) (A x * D v) 0 :=
    (hd.const_mul (A x)).sub_const 1
  have ht := trace_derivative (hf.mul hf)
  simp only [h0, map_one, mul_one, map_add] at ht
  rw [trace_cycle (A x * D v) (A x - 1), ← mul_assoc (A x - 1) (A x) (D v)] at ht
  simp only [map_mul]
  exact ht

private lemma inverse_variation (A : G →* EndR E) (hA : Continuous A)
    {p : ℝ → G} {W : EndR E} (h0 : p 0 = 1) (hp : ContinuousAt p 0)
    (hd : HasDerivAt (fun t => A (p t)) W 0) :
    HasDerivAt (fun t => A ((p t)⁻¹)) (-W) 0 := by
  have hc : ContinuousAt (fun t => A ((p t)⁻¹)) 0 :=
    hA.continuousAt.comp hp.inv
  unfold ContinuousAt at hc
  simp only [h0, inv_one, map_one] at hc
  have hi : Tendsto (fun t => A ((p t)⁻¹)) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    hc.mono_left nhdsWithin_le_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht := (hi.mul (hasDerivAt_iff_tendsto_slope.mp hd)).neg
  rw [one_mul] at ht
  refine ht.congr' (Filter.Eventually.of_forall fun t => ?_)
  change -(A ((p t)⁻¹) * ((t - 0)⁻¹ • (A (p t) - A (p 0)))) =
    (t - 0)⁻¹ • (A ((p t)⁻¹) - A ((p 0)⁻¹))
  rw [h0, inv_one, map_one, mul_smul_comm, mul_sub, ← map_mul,
    inv_mul_cancel, map_one, mul_one, ← smul_neg, neg_sub]

private lemma left_variation (A : G →* EndR E) (D : E →L[ℝ] EndR E)
    (hA : Continuous A) (x : G) {v : E} {p : ℝ → G}
    (h0 : p 0 = 1) (hp : ContinuousAt p 0)
    (hd : HasDerivAt (fun t => A (p t)) (D v) 0) :
    HasDerivAt (fun t => score (A ((p t)⁻¹ * x)))
      (-normalForm D (A x) v + -normalForm D (A x) v) 0 := by
  have hi := inverse_variation A hA h0 hp hd
  have hf : HasDerivAt (fun t => A ((p t)⁻¹) * A x - 1) (-(D v) * A x) 0 :=
    (hi.mul_const (A x)).sub_const 1
  have ht := trace_derivative (hf.mul hf)
  have he : opTrace E (-(D v) * A x * (A x - 1)) = -normalForm D (A x) v := by
    change opTrace E (-(D v) * A x * (A x - 1)) =
      -opTrace E ((A x - 1) * A x * D v)
    rw [neg_mul, neg_mul, map_neg, mul_assoc, trace_cycle (D v),
      show A x * (A x - 1) = (A x - 1) * A x by
        rw [mul_sub, sub_mul, mul_one, one_mul]]
  simp only [h0, inv_one, map_one, one_mul, map_add] at ht
  rw [trace_cycle (A x - 1) (-(D v) * A x), he] at ht
  simp only [map_mul]
  exact ht

private lemma transverse_pair (A : G →* EndR E) (D : E →L[ℝ] EndR E)
    (hA : Continuous A) {K : Set G}
    (hm : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, score (A x) < score (A y) → y ∈ interior K)
    {x y : G} (hx : x ∈ K) (hy : y ∈ K) {v : E}
    (hv : normalForm D (A x) v < 0) (hw : 0 < normalForm D (A y) v)
    {p : ℝ → G} (h0 : p 0 = 1) (hp : ContinuousAt p 0)
    (hd : HasDerivAt (fun t => A (p t)) (D v) 0) :
    y * x ∈ interior (reach K 2) := by
  let a : ℝ → G := fun t => y * p t
  let b : ℝ → G := fun t => (p t)⁻¹ * x
  have ha0 : a 0 = y := by simp [a, h0]
  have hb0 : b 0 = x := by simp [b, h0]
  have ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have h : ContinuousAt a 0 := continuousAt_const.mul hp
    unfold ContinuousAt at h
    rw [ha0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h : ContinuousAt b 0 := hp.inv.mul continuousAt_const
    unfold ContinuousAt at h
    rw [hb0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hra : ∀ᶠ t in 𝓝[>] (0 : ℝ), score (A y) < score (A (a t)) := by
    simpa only [a, h0, mul_one] using
      rising (right_variation A D y h0 hd) (by linarith)
  have hrb : ∀ᶠ t in 𝓝[>] (0 : ℝ), score (A x) < score (A (b t)) := by
    simpa only [b, h0, inv_one, one_mul] using
      rising (left_variation A D hA x h0 hp hd) (by linarith)
  obtain ⟨t, hat, hbt, hat', hbt'⟩ := ((ha.eventually (hm y hy)).and
    ((hb.eventually (hm x hx)).and (hra.and hrb))).exists
  have h := interior_pair (hat hat') (interior_subset (hbt hbt'))
  rw [show a t * b t = y * x by dsimp only [a, b]; group] at h
  exact h

/- If all conjugate boundary normals were positive multiples, boundedness
of their orbit would make all those multiples equal to one. Local
injectivity of the normal map would then force centrality. -/
private lemma separating_conjugate (A : G →* EndR E) (D : E →L[ℝ] EndR E)
    (hA : Continuous A) {K : Set G} (hc : IsCompact K) (hk : K ∈ 𝓝 (1 : G))
    (hn : ∀ g x : G, x ∈ K → g * x * g⁻¹ ∈ K)
    (hinj : Set.InjOn (fun x => normalForm D (A x)) K)
    (hcentral : ∀ x : G, (∀ᶠ g in 𝓝 (1 : G), g * x * g⁻¹ = x) → A x = 1)
    (hcov : ∀ (g x : G) (v : E),
      normalForm D (A (g * x * g⁻¹)) (A g v) = normalForm D (A x) v)
    {x : G} (hx : x ∈ K) (hx1 : x ≠ 1) :
    ∃ g ∈ K, ∃ v : E, normalForm D (A x) v < 0 ∧
      0 < normalForm D (A (g * x * g⁻¹)) v := by
  classical
  have h1 : (1 : G) ∈ K := mem_of_mem_nhds hk
  have hzero : normalForm D (A (1 : G)) = 0 := by
    apply LinearMap.ext
    intro v
    change opTrace E ((A (1 : G) - 1) * A 1 * D v) = 0
    rw [map_one, sub_self, zero_mul, zero_mul, map_zero]
  obtain ⟨v₀, hv₀⟩ : ∃ v : E, normalForm D (A x) v ≠ 0 := by
    by_contra h
    apply hx1
    apply hinj hx h1
    change normalForm D (A x) = normalForm D (A 1)
    rw [hzero]
    apply LinearMap.ext
    intro v
    by_contra hv
    exact h ⟨v, hv⟩
  let v := (normalForm D (A x) v₀)⁻¹ • v₀
  have hv : normalForm D (A x) v = 1 := by
    dsimp only [v]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
  let f : G → ℝ := fun g => normalForm D (A (g * x * g⁻¹)) v
  have hf : f 1 = 1 := by simpa [f] using hv
  have hbound : BddAbove (Set.range f) := by
    have hh : Continuous (fun z => (A z - 1) * A z * D v) :=
      ((hA.sub continuous_const).mul hA).mul continuous_const
    have ht : Continuous (fun z => normalForm D (A z) v) :=
      (opTrace E).continuous.comp hh
    apply (hc.image ht).bddAbove.mono
    rintro _ ⟨g, rfl⟩
    exact ⟨g * x * g⁻¹, hn g x hx, rfl⟩
  have hcov' (g y : G) (w : E) :
      normalForm D (A (g * y * g⁻¹)) w = normalForm D (A y) (A g⁻¹ w) := by
    have h := hcov g y (A g⁻¹ w)
    have he : A g (A g⁻¹ w) = w := by
      change (A g * A g⁻¹) w = w
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [he] at h
    exact h
  by_contra hfail
  have hcomm : ∀ᶠ g in 𝓝 (1 : G), g * x * g⁻¹ = x := by
    filter_upwards [hk] with h hh
    have hrs := positive_ray (M := normalForm D (A (h * x * h⁻¹))) hv
      (fun w hw hw' => hfail ⟨h, hh, w, hw, hw'⟩)
    have hscale : normalForm D (A (h * x * h⁻¹)) v = 1 := by
      apply bounded_scale f hf hbound hrs.1 h
      intro g
      change normalForm D (A (g * h * x * (g * h)⁻¹)) v =
        normalForm D (A (h * x * h⁻¹)) v * normalForm D (A (g * x * g⁻¹)) v
      rw [show g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ by group,
        hcov' g (h * x * h⁻¹) v, hcov' g x v]
      exact hrs.2 _
    apply hinj (hn h x hx) hx
    apply LinearMap.ext
    intro w
    rw [hrs.2 w, hscale, one_mul]
  apply hx1
  apply hinj hx h1
  change normalForm D (A x) = normalForm D (A 1)
  rw [hcentral x hcomm, map_one]

end TraceGeometry

section ChartGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace E G]

private lemma chart_subsequence {K : Set G} (hc : IsCompact K)
    (hs : K ⊆ (chartAt E (1 : G)).source)
    (u : ℕ → G) (hu : ∀ n, u n ∈ K) :
    ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  let e := chartAt E (1 : G)
  have hcompact : IsCompact (e '' K) := hc.image_of_continuousOn (e.continuousOn.mono hs)
  have him (n : ℕ) : (e ∘ u) n ∈ e '' K := ⟨u n, hu n, rfl⟩
  obtain ⟨z, hz, φ, hφ, ht⟩ := hcompact.tendsto_subseq him
  obtain ⟨x, hx, rfl⟩ := hz
  have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have h : ContinuousAt e.symm (e x) := e.symm.continuousAt (e.map_source (hs hx))
    unfold ContinuousAt at h
    rwa [e.left_inv (hs hx)] at h
  refine ⟨x, hx, φ, hφ, (he.comp ht).congr' ?_⟩
  exact Filter.Eventually.of_forall fun n => e.left_inv (hs (hu (φ n)))

private lemma chart_core (A : G →* EndR E) (D : E →L[ℝ] EndR E)
    (hd : HasStrictFDerivAt (fun z => A ((chartAt E (1 : G)).symm z)) D
      (unitCoord E G))
    (hn : ∀ v : E, v ≠ 0 → opTrace E (D v * D v) < 0) :
    ∃ C : Set G, IsCompact C ∧ C ∈ 𝓝 (1 : G) ∧ C ⊆ (chartAt E (1 : G)).source ∧
      (∀ x ∈ C, x ≠ 1 → score (A x) < 0) ∧
      Set.InjOn (fun x => normalForm D (A x)) C := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := chartAt E (1 : G)
  let c := unitCoord E G
  let M : E → EndR E := fun z => A (e.symm z)
  have hs : (1 : G) ∈ e.source := mem_chart_source E 1
  have ht : c ∈ e.target := e.map_source hs
  have he : e.symm c = 1 := e.left_inv hs
  have h0 : M c = 1 := by dsimp only [M]; rw [he, map_one]
  obtain ⟨s, hsn, t, htn, hst⟩ :=
    mem_nhds_prod_iff.mp (negative_secants M D c h0 hd hn)
  have hu : s ∩ (t ∩ e.target) ∈ 𝓝 c :=
    inter_mem hsn (inter_mem htn (e.open_target.mem_nhds ht))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hu
  let B := Metric.closedBall c (r / 2)
  have hb : B ⊆ s ∩ (t ∩ e.target) :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  let C := e.symm '' B
  have hct : B ⊆ e.target := fun _ hz => (hb hz).2.2
  have hc : IsCompact C := (isCompact_closedBall c (r / 2)).image_of_continuousOn
    (e.symm.continuousOn.mono hct)
  have hcn : C ∈ 𝓝 (1 : G) := by
    have hmem : ∀ᶠ x in 𝓝 (1 : G), e x ∈ B :=
      Filter.Tendsto.eventually (e.continuousAt hs)
        (Metric.closedBall_mem_nhds c (half_pos hr))
    filter_upwards [e.open_source.mem_nhds hs, hmem] with x hx hxb
    exact ⟨e x, hxb, e.left_inv hx⟩
  have hcs : C ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.symm.map_source (hct hz)
  refine ⟨C, hc, hcn, hcs, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ hne
    have hzc : z ≠ c := by
      intro h
      apply hne
      rw [h, he]
    have hp : (z, c) ∈ s ×ˢ t := ⟨(hb hz).1, mem_of_mem_nhds htn⟩
    have hneg := (hst hp hzc).1
    change opTrace E ((M z - M c) * (M z - M c)) < 0 at hneg
    rw [h0] at hneg
    exact hneg
  · intro x hx y hy hxy
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    by_cases hzw : z = w
    · rw [hzw]
    · have hp : (z, w) ∈ s ×ˢ t := ⟨(hb hz).1, (hb hw).2.1⟩
      exact ((hst hp hzw).2 hxy).elim

private lemma continuous_action (A : G →* EndR E) (D : E →L[ℝ] EndR E)
    (hd : HasStrictFDerivAt (fun z => A ((chartAt E (1 : G)).symm z)) D
      (unitCoord E G)) : Continuous A := by
  let e := chartAt E (1 : G)
  have hs : (1 : G) ∈ e.source := mem_chart_source E 1
  have h1 : ContinuousAt A 1 := by
    have hm : Tendsto (fun z => A (e.symm z)) (𝓝 (e 1))
        (𝓝 (A (e.symm (e 1)))) := hd.hasFDerivAt.continuousAt
    rw [e.left_inv hs] at hm
    have he : Tendsto e (𝓝 (1 : G)) (𝓝 (e 1)) := e.continuousAt hs
    unfold ContinuousAt
    refine (hm.comp he).congr' ?_
    filter_upwards [e.open_source.mem_nhds hs] with x hx
    exact congrArg A (e.left_inv hx)
  apply continuous_iff_continuousAt.mpr
  intro g
  have hleft : Tendsto (fun x : G => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    have h : ContinuousAt (fun x : G => g⁻¹ * x) g := continuousAt_const.mul continuousAt_id
    unfold ContinuousAt at h
    simpa only [inv_mul_cancel] using h
  have ht : Tendsto (fun x : G => A (g⁻¹ * x)) (𝓝 g) (𝓝 (A 1)) :=
    Filter.Tendsto.comp h1 hleft
  have ht' : Tendsto (fun x : G => A g * A (g⁻¹ * x)) (𝓝 g) (𝓝 (A g * A 1)) :=
    tendsto_const_nhds.mul ht
  unfold ContinuousAt
  simpa only [← map_mul, ← mul_assoc, mul_inv_cancel, one_mul, mul_one] using ht'

private lemma compact_criterion [T2Space G] [ConnectedSpace G]
    (A : G →* EndR E) (D : E →L[ℝ] EndR E)
    (hd : HasStrictFDerivAt (fun z => A ((chartAt E (1 : G)).symm z)) D
      (unitCoord E G))
    (hcentral : ∀ x : G, (∀ᶠ g in 𝓝 (1 : G), g * x * g⁻¹ = x) → A x = 1)
    (hcurves : ∀ v : E, ∃ p : ℝ → G, p 0 = 1 ∧ ContinuousAt p 0 ∧
      HasDerivAt (fun t => A (p t)) (D v) 0 ∧
      ∀ g : G, HasDerivAt (fun t => A (g * p t * g⁻¹)) (D (A g v)) 0)
    (hn : ∀ v : E, v ≠ 0 → opTrace E (D v * D v) < 0) : CompactSpace G := by
  have hA := continuous_action A D hd
  have hcov (g x : G) (v : E) :
      normalForm D (A (g * x * g⁻¹)) (A g v) = normalForm D (A x) v := by
    obtain ⟨p, h0, _, hp, hp'⟩ := hcurves v
    let q : ℝ → G := fun t => g * p t * g⁻¹
    have hq0 : q 0 = 1 := by simp [q, h0]
    have hq := right_variation A D (g * x * g⁻¹) (p := q) (v := A g v) hq0 (hp' g)
    have he : (fun t => score (A (g * x * g⁻¹ * q t))) =
        (fun t => score (A (x * p t))) := by
      funext t
      rw [show g * x * g⁻¹ * q t = g * (x * p t) * g⁻¹ by dsimp only [q]; group,
        score_conjugate]
    rw [he] at hq
    have h := hq.unique (right_variation A D x h0 hp)
    linarith
  obtain ⟨C, hc, hc1, hcs, hneg, hinj⟩ := chart_core A D hd hn
  have hsub : Continuous (fun x => A x - 1) := hA.sub continuous_const
  have hf : Continuous (fun x => score (A x)) :=
    (opTrace E).continuous.comp (hsub.mul hsub)
  have hf1 : score (A 1) = 0 := by simp [score]
  obtain ⟨K, hkc, hk, hKC, hnormal, hmove, hsmall⟩ :=
    invariant_core hc hc1 hf hf1 hneg (score_conjugate A)
  have h1 : (1 : G) ∈ K := mem_of_mem_nhds hk
  have hseq := chart_subsequence (E := E) hkc (hKC.trans hcs)
  apply compact_of_variations hkc h1 hnormal hseq hsmall
  intro x hx
  by_cases hx1 : x = 1
  · subst x
    refine ⟨1, h1, ?_⟩
    have hi : (1 : G) ∈ interior K := mem_interior_iff_mem_nhds.mpr hk
    simpa using interior_pair hi h1
  · have hi : Set.InjOn (fun z => normalForm D (A z)) K := by
      intro a ha b hb hab
      exact hinj (hKC ha) (hKC hb) hab
    obtain ⟨g, hg, v, hv, hw⟩ :=
      separating_conjugate A D hA hkc hk hnormal hi hcentral hcov hx hx1
    obtain ⟨p, h0, hp, hp', _⟩ := hcurves v
    exact ⟨g, hg, transverse_pair A D hA hmove hx (hnormal g x hx) hv hw h0 hp hp'⟩

end ChartGeometry

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G]

/- Apply the chain rule in coordinates before substituting the concrete
adjoint action. The local inverse-chart identity is sufficient because
all derivatives here are taken at zero. -/
private lemma conjugated_path_derivative
    (A : G → EndR E) (D : E →L[ℝ] EndR E) (e : E → G) (c : E)
    (hd : HasFDerivAt (fun z => A (e z)) D c)
    (g : G) (C : E → E) (hc : C c = c) (hg : HasFDerivAt C (A g) c)
    (hcancel : ∀ᶠ z in 𝓝 c, e (C z) = g * e z * g⁻¹)
    (q : ℝ → E) (v : E) (hq0 : q 0 = c) (hq : HasDerivAt q v 0) :
    HasDerivAt (fun t => A (g * e (q t) * g⁻¹)) (D (A g v)) 0 := by
  have hg' : HasFDerivAt C (A g) (q 0) := by
    rw [hq0]
    exact hg
  let r : ℝ → E := fun t => C (q t)
  have hr : HasDerivAt r (A g v) 0 := hg'.comp_hasDerivAt 0 hq
  have hr0 : r 0 = c := (congrArg C hq0).trans hc
  have hd' : HasFDerivAt (fun z => A (e z)) D (r 0) := by
    rw [hr0]
    exact hd
  have hh : HasDerivAt (fun t => A (e (r t))) (D (A g v)) 0 :=
    hd'.comp_hasDerivAt 0 hr
  have ht : Tendsto q (𝓝 (0 : ℝ)) (𝓝 c) := by
    rw [← hq0]
    exact hq.continuousAt
  have heq : (fun t => A (g * e (q t) * g⁻¹)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => A (e (r t))) := by
    filter_upwards [ht.eventually hcancel] with t h
    exact congrArg A h.symm
  exact hh.congr_of_eventuallyEq heq

private lemma action_paths [TopologicalSpace G]
    (A : G → EndR E) (D : E →L[ℝ] EndR E) (e : E → G) (c : E)
    (he : e c = 1) (hec : ContinuousAt e c)
    (hd : HasFDerivAt (fun z => A (e z)) D c)
    (C : G → E → E)
    (hC : ∀ g : G, C g c = c ∧ HasFDerivAt (C g) (A g) c ∧
      ∀ᶠ z in 𝓝 c, e (C g z) = g * e z * g⁻¹)
    (v : E) :
    ∃ p : ℝ → G, p 0 = 1 ∧ ContinuousAt p 0 ∧
      HasDerivAt (fun t => A (p t)) (D v) 0 ∧
      ∀ g : G, HasDerivAt (fun t => A (g * p t * g⁻¹)) (D (A g v)) 0 := by
  let q : ℝ → E := fun t => t • v + c
  have hq0 : q 0 = c := by simp [q]
  have hq : HasDerivAt q v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).add_const c
  let p : ℝ → G := fun t => e (q t)
  have hp0 : p 0 = 1 := (congrArg e hq0).trans he
  have hp : ContinuousAt p 0 := by
    have h : ContinuousAt e (q 0) := by
      rw [hq0]
      exact hec
    have hq' := hq.continuousAt
    unfold ContinuousAt at h hq' ⊢
    exact h.comp hq'
  have hd' : HasFDerivAt (fun z => A (e z)) D (q 0) := by
    rw [hq0]
    exact hd
  have hp' : HasDerivAt (fun t => A (p t)) (D v) 0 :=
    hd'.comp_hasDerivAt 0 hq
  refine ⟨p, hp0, hp, hp', ?_⟩
  intro g
  obtain ⟨hc, hg, hcancel⟩ := hC g
  exact conjugated_path_derivative A D e c hd g (C g) hc hg hcancel q v hq0 hq

end Curves

section ActualAdjoint

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]

private def adjAt (g : G) : EndR E :=
  fderiv ℝ (coordMap E E (conjugateBy g)) (unitCoord E G)

private lemma adjAt_of_central (g : G)
    (hg : ∀ᶠ h in 𝓝 (1 : G), h * g * h⁻¹ = g) : adjAt E G g = 1 := by
  let e := chartAt E (1 : G)
  let c := unitCoord E G
  have hs : (1 : G) ∈ e.source := mem_chart_source E 1
  have ht : c ∈ e.target := e.map_source hs
  have he : e.symm c = 1 := e.left_inv hs
  have hi : Tendsto e.symm (𝓝 c) (𝓝 (1 : G)) := by
    have h : ContinuousAt e.symm c := e.symm.continuousAt ht
    unfold ContinuousAt at h
    rwa [he] at h
  have heq : coordMap E E (conjugateBy g) =ᶠ[𝓝 c] (fun z : E => z) := by
    filter_upwards [e.open_target.mem_nhds ht, hi.eventually hg] with z hz hcomm
    change e (g * e.symm z * g⁻¹) = z
    have hm : g * e.symm z = e.symm z * g := by
      calc
        _ = (e.symm z * g * (e.symm z)⁻¹) * e.symm z := by rw [hcomm]
        _ = _ := by group
    rw [hm, mul_assoc, mul_inv_cancel, mul_one, e.right_inv hz]
  have hid : HasFDerivAt (fun z : E => z) (1 : EndR E) c :=
    hasFDerivAt_id (𝕜 := ℝ) c
  exact (hid.congr_of_eventuallyEq heq).fderiv

variable [LieGroup 𝓘(ℝ, E) ∞ G]

private lemma conjugation_facts (g : G) :
    coordMap E E (conjugateBy g) (unitCoord E G) = unitCoord E G ∧
    HasFDerivAt (coordMap E E (conjugateBy g)) (adjAt E G g) (unitCoord E G) ∧
    ∀ᶠ z in 𝓝 (unitCoord E G),
      (chartAt E (1 : G)).symm (coordMap E E (conjugateBy g) z) =
        conjugateBy g ((chartAt E (1 : G)).symm z) := by
  let e := chartAt E (1 : G)
  let c := unitCoord E G
  have hs : (1 : G) ∈ e.source := mem_chart_source E 1
  have ht : c ∈ e.target := e.map_source hs
  have he : e.symm c = 1 := e.left_inv hs
  have hg : conjugateBy g 1 = 1 := by simp [conjugateBy]
  have a : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun _ : G => g) := contMDiff_const
  have b : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y : G => y) := contMDiff_id
  have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (conjugateBy g) := (a.mul b).mul a.inv
  refine ⟨?_, ?_, ?_⟩
  · change e (conjugateBy g (e.symm c)) = e 1
    rw [he, hg]
  · have h' := h (1 : G)
    rw [contMDiffAt_iff] at h'
    have d := h'.2.contDiffAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro z _
      exact ⟨z, rfl⟩)
    change ContDiffAt ℝ ∞
      (fun z : E => chartAt E (conjugateBy g 1)
        (conjugateBy g ((chartAt E (1 : G)).symm z))) (unitCoord E G) at d
    rw [hg] at d
    exact (d.differentiableAt (by decide)).hasFDerivAt
  · have hi : ContinuousAt (fun z => conjugateBy g (e.symm z)) c :=
      h.continuous.continuousAt.comp (e.symm.continuousAt ht)
    unfold ContinuousAt at hi
    simp only [he, hg] at hi
    filter_upwards [hi (e.open_source.mem_nhds hs)] with z hz
    exact e.left_inv hz

private def adjAction : G →* EndR E where
  toFun := adjAt E G
  map_one' := adjAt_of_central E G 1 (by simp)
  map_mul' := by
    intro g h
    obtain ⟨_, hdg, _⟩ := conjugation_facts E G g
    obtain ⟨hh, hdh, hcancel⟩ := conjugation_facts E G h
    have hdg' : HasFDerivAt (coordMap E E (conjugateBy g)) (adjAt E G g)
        (coordMap E E (conjugateBy h) (unitCoord E G)) := by
      rw [hh]
      exact hdg
    have hc := hdg'.comp (unitCoord E G) hdh
    have heq : coordMap E E (conjugateBy (g * h)) =ᶠ[𝓝 (unitCoord E G)]
        (coordMap E E (conjugateBy g) ∘ coordMap E E (conjugateBy h)) := by
      filter_upwards [hcancel] with z hz
      let e := chartAt E (1 : G)
      change e (g * h * e.symm z * (g * h)⁻¹) =
        e (g * e.symm (coordMap E E (conjugateBy h) z) * g⁻¹)
      change e.symm (coordMap E E (conjugateBy h) z) = h * e.symm z * h⁻¹ at hz
      rw [hz]
      exact congrArg e (by group)
    exact (hc.congr_of_eventuallyEq heq).fderiv

private lemma adjoint_jet :
    HasStrictFDerivAt (fun z => adjAction E G ((chartAt E (1 : G)).symm z))
      (tangentBracket ℝ E G) (unitCoord E G) := by
  have a : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have h : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun p : G × G => conjugateBy p.1 p.2) := (a.mul b).mul a.inv
  have h0 := h ((1 : G), (1 : G))
  rw [contMDiffAt_iff] at h0
  have d := h0.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1, z.2⟩, rfl⟩)
  change ContDiffAt ℝ ∞
    (fun z : E × E => chartAt E (conjugateBy (1 : G) 1)
      (conjugateBy ((chartAt E (1 : G)).symm z.1)
        ((chartAt E (1 : G)).symm z.2)))
    (unitCoord E G, unitCoord E G) at d
  rw [show conjugateBy (1 : G) 1 = 1 by simp [conjugateBy]] at d
  have hj : ContDiffAt ℝ ∞ (Function.uncurry (conjugationCoord E G))
      (unitCoord E G, unitCoord E G) := d
  have h1 : ContDiffAt ℝ 1 (adjointCoord ℝ E G) (unitCoord E G) := by
    exact hj.fderiv (g := fun _ : E => unitCoord E G) contDiffAt_const (by decide)
  change HasStrictFDerivAt (adjointCoord ℝ E G)
    (fderiv ℝ (adjointCoord ℝ E G) (unitCoord E G)) (unitCoord E G)
  have hf := (h1.differentiableAt (by decide)).hasFDerivAt
  apply h1.hasStrictFDerivAt <;> first | exact hf | decide

private lemma adjoint_curves (v : E) :
    ∃ p : ℝ → G, p 0 = 1 ∧ ContinuousAt p 0 ∧
      HasDerivAt (fun t => adjAction E G (p t)) (tangentBracket ℝ E G v) 0 ∧
      ∀ g : G, HasDerivAt (fun t => adjAction E G (g * p t * g⁻¹))
        (tangentBracket ℝ E G (adjAction E G g v)) 0 := by
  let e := chartAt E (1 : G)
  have hs : (1 : G) ∈ e.source := mem_chart_source E 1
  have he : e.symm (unitCoord E G) = 1 := e.left_inv hs
  have hec : ContinuousAt e.symm (unitCoord E G) :=
    e.symm.continuousAt (e.map_source hs)
  exact action_paths (adjAction E G) (tangentBracket ℝ E G)
    e.symm (unitCoord E G) he hec (adjoint_jet E G).hasFDerivAt
    (fun g => coordMap E E (conjugateBy g)) (conjugation_facts E G) v

end ActualAdjoint

/-- The real Killing form of the tangent Lie algebra in the identity chart. -/
def realKilling (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (x y : E) : ℝ :=
  LinearMap.trace ℝ E ((tangentBracket ℝ E G x).toLinearMap *
    (tangentBracket ℝ E G y).toLinearMap)

private lemma real_compactness (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G]
    (hn : ∀ x : E, x ≠ 0 → realKilling E G x x < 0) : CompactSpace G := by
  have a : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have i : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun g : G => g) := contMDiff_id
  letI : IsTopologicalGroup G :=
    { continuous_mul := (a.mul b).continuous
      continuous_inv := i.inv.continuous }
  letI : T2Space G := chart_hausdorff E G
  exact compact_criterion (adjAction E G) (tangentBracket ℝ E G)
    (adjoint_jet E G) (fun x hx => adjAt_of_central E G x hx)
    (adjoint_curves E G) hn

section ChangeOfScalars

private lemma trace_coordinates {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 V) (T : Module.End 𝕜 V) :
    LinearMap.trace 𝕜 V T = ∑ i, b.repr (T (b i)) i := by
  classical
  have h : LinearMap.trace 𝕜 V T = Matrix.trace (LinearMap.toMatrix b b T) := by
    apply LinearMap.trace_eq_matrix_trace
  rw [h]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/- An embedding semilinear over the canonical map ℝ → ℂ is real-linear
into the underlying real vector space. Bijectivity of the sum map
expresses precisely the direct sum with its imaginary copy. -/
private lemma trace_real_form {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {S : Type*} [AddCommGroup S] [Module ℂ S]
    [FiniteDimensional ℂ S] (j : E →ₛₗ[algebraMap ℝ ℂ] S)
    (hs : Function.Bijective (fun p : E × E => j p.1 + Complex.I • j p.2))
    (T : Module.End ℝ E) (U : Module.End ℂ S)
    (hT : ∀ x : E, U (j x) = j (T x)) :
    LinearMap.trace ℂ S U = (LinearMap.trace ℝ E T : ℂ) := by
  classical
  let ι := Fin (Module.finrank ℝ E)
  let b := Module.finBasis ℝ E
  let C : (ι → ℂ) →ₗ[ℂ] S :=
    { toFun := fun z => ∑ i, z i • j (b i)
      map_add' := by
        intro z w
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r z
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
          smul_smul, smul_eq_mul] }
  let R : E → ι → ℂ := fun x i => (b.equivFun x i : ℂ)
  have hR (x : E) : C (R x) = j x := by
    change (∑ i : ι, (b.repr x i : ℂ) • j (b i)) = j x
    have h := congrArg j (b.sum_repr x)
    rw [map_sum] at h
    simp only [map_smulₛₗ] at h
    exact h
  let V : E × E → ι → ℂ := fun p => R p.1 + Complex.I • R p.2
  have hV (p : E × E) : C (V p) = j p.1 + Complex.I • j p.2 := by
    simp only [V, map_add, map_smul, hR]
  have hv : Function.Surjective V := by
    intro z
    refine ⟨(b.equivFun.symm (fun i => (z i).re),
      b.equivFun.symm (fun i => (z i).im)), ?_⟩
    funext i
    simp only [V, R, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      LinearEquiv.apply_symm_apply]
    rw [mul_comm, Complex.re_add_im]
  have hC : Function.Bijective C := by
    constructor
    · intro z w h
      obtain ⟨p, rfl⟩ := hv z
      obtain ⟨q, rfl⟩ := hv w
      rw [hV, hV] at h
      exact congrArg V (hs.1 h)
    · intro z
      obtain ⟨p, hp⟩ := hs.2 z
      exact ⟨V p, (hV p).trans hp⟩
  let e := LinearEquiv.ofBijective C hC
  let c : Module.Basis ι ℂ S := Module.Basis.ofEquivFun e.symm
  have hcoord (x : E) (i : ι) : c.repr (j x) i = (b.repr x i : ℂ) := by
    change e.symm (j x) i = R x i
    have he : e (R x) = j x := hR x
    rw [← he, e.symm_apply_apply]
  have hbase (i : ι) : c i = j (b i) := by
    apply c.repr.injective
    apply Finsupp.ext
    intro k
    rw [hcoord, c.repr_self, b.repr_self]
    by_cases hik : i = k
    · subst k
      simp
    · simp [Ne.symm hik]
  rw [trace_coordinates c, trace_coordinates b]
  change (∑ i, c.repr (U (c i)) i) =
    (algebraMap ℝ ℂ) (∑ i, b.repr (T (b i)) i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hbase, hT]
  exact hcoord (T (b i)) i

end ChangeOfScalars

/-- A connected finite-dimensional real Lie group with negative definite
Killing form is compact. The second assertion includes the equality of
Killing forms on a prescribed compact real form, the resulting real
negative definiteness and compactness of the same group. -/
theorem compact_of_negative_killing
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type*) [Group H] [TopologicalSpace H] [ChartedSpace E H]
    [LieGroup 𝓘(ℝ, E) ∞ H] [ConnectedSpace H] :
    ((∀ x : E, x ≠ 0 → realKilling E H x x < 0) → CompactSpace H) ∧
    (∀ (S : Type*) [LieRing S] [LieAlgebra ℂ S] [FiniteDimensional ℂ S]
      [LieAlgebra.IsSemisimple ℂ S] (j : E →ₛₗ[algebraMap ℝ ℂ] S),
      (∀ x y : E, j (tangentBracket ℝ E H x y) = ⁅j x, j y⁆) →
      Function.Bijective (fun p : E × E => j p.1 + Complex.I • j p.2) →
      (∀ x y : E, (LieModule.traceForm ℂ S S (j x) (j y)).im = 0) →
      (∀ x : E, x ≠ 0 → (LieModule.traceForm ℂ S S (j x) (j x)).re < 0) →
      (∀ x y : E, LieModule.traceForm ℂ S S (j x) (j y) =
        (realKilling E H x y : ℂ)) ∧
      (∀ x : E, x ≠ 0 → realKilling E H x x < 0) ∧ CompactSpace H) := by
  refine ⟨real_compactness E H, ?_⟩
  intro S instRing instAlg instFin instSemi j hbr hsum _hreal hneg
  have heq (x y : E) : LieModule.traceForm ℂ S S (j x) (j y) =
      (realKilling E H x y : ℂ) := by
    change LinearMap.trace ℂ S
      (LieModule.toEnd ℂ S S (j x) * LieModule.toEnd ℂ S S (j y)) =
      (LinearMap.trace ℝ E ((tangentBracket ℝ E H x).toLinearMap *
        (tangentBracket ℝ E H y).toLinearMap) : ℂ)
    apply trace_real_form j hsum
    intro z
    change ⁅j x, ⁅j y, j z⁆⁆ = j (tangentBracket ℝ E H x (tangentBracket ℝ E H y z))
    rw [hbr, hbr]
  have hn (x : E) (hx : x ≠ 0) : realKilling E H x x < 0 := by
    have h := hneg x hx
    rw [heq x x] at h
    exact h
  exact ⟨heq, hn, real_compactness E H hn⟩

end

end NzLean.Algebra.NegativeKillingFormCompactness