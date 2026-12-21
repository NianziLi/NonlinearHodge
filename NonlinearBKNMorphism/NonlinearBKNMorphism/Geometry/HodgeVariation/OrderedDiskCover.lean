import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticMarkingRigidity
import NonlinearBKNMorphism.Geometry.HodgeVariation.LocalPoissonReplacement

noncomputable section
open Topology Metric Filter Set
open scoped Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

variable {X : Type*} [TopologicalSpace X]

private theorem inside_connected (d : UnitChart X) : IsPreconnected d.inside := by
  have ht : ball (0 : ℂ) 1 ⊆ d.e.target := ball_subset_closedBall.trans d.domain
  have he : d.inside = d.e.symm '' ball 0 1 := by
    ext x
    constructor
    · intro hx
      exact ⟨_, hx.2, d.e.left_inv hx.1⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨d.e.map_target (ht hz), ?_⟩
      change d.e (d.e.symm z) ∈ ball 0 1
      rwa [d.e.right_inv (ht hz)]
  rw [he]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (d.e.symm.continuousOn.mono ht)

private theorem largeDisk [ChartedSpace ℂ X] (h : ComplexAtlas X) (x : X) :
    ∃ d : UnitChart X, x ∈ d.inside ∧
      (∀ y ∈ d.inside, AnalyticAt ℂ (d.e ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)) ∧
      closedBall (0 : ℂ) 2 ⊆ d.e.target := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let φ := (Homeomorph.subRight (e x)).trans (Homeomorph.mulRight₀ (r:ℂ)⁻¹ (inv_ne_zero hne))
  let f := e.transHomeomorph φ
  have hφ (z : ℂ) : φ.symm z = z * (r : ℂ) + e x := by
    change z * ((r : ℂ)⁻¹)⁻¹ + e x = _
    rw [inv_inv]
  have ht : closedBall (0 : ℂ) 2 ⊆ f.target := by
    intro z hz
    change φ.symm z ∈ e.target
    rw [hφ]
    apply hsub
    have hz' : ‖z‖ ≤ 2 := by simpa using hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right hz' hr.le).trans (by dsimp [r]; linarith)
  let d : UnitChart X := ⟨f, (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2)).trans ht⟩
  refine ⟨d, ⟨hx, ?_⟩, ?_, ht⟩
  · change (e x - e x) * (r : ℂ)⁻¹ ∈ ball 0 1
    simp
  · intro y hy
    have ha := h y x y (mem_chart_source ℂ y) hy.1
    exact (ha.sub analyticAt_const).mul analyticAt_const

/-- Minimize cardinality among finite subcovers. Each remaining member
has a point in none of the other members, also when the indexing family
has repetitions. -/
private theorem essentialCover [CompactSpace X]
    (D : X → Set X) (ho : ∀ a, IsOpen (D a)) (hc : ∀ a, a ∈ D a) :
    ∃ s : Finset X, (∀ x, ∃ a ∈ s, x ∈ D a) ∧
      ∀ a ∈ s, ∃ x ∈ D a, ∀ b ∈ s, x ∈ D b → b = a := by
  let cov (s : Finset X) := ∀ x, ∃ a ∈ s, x ∈ D a
  have hex : ∃ n : ℕ, ∃ s : Finset X, s.card = n ∧ cov s := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover D ho
      (fun x _ => mem_iUnion.mpr ⟨x, hc x⟩)
    refine ⟨s.card, s, rfl, ?_⟩
    intro x
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨i, hi, hxi⟩
  obtain ⟨s, hs, hcov⟩ := Nat.find_spec hex
  refine ⟨s, hcov, ?_⟩
  intro a ha
  have hlt : (s.erase a).card < Nat.find hex := by
    rw [← hs]
    exact Finset.card_erase_lt_of_mem ha
  have hn : ¬ cov (s.erase a) := fun h => Nat.find_min hex hlt ⟨_, rfl, h⟩
  unfold cov at hn
  push Not at hn
  obtain ⟨x, hx⟩ := hn
  have hu (b : X) (hb : b ∈ s) (hm : x ∈ D b) : b = a := by
    by_contra hne
    exact hx b (Finset.mem_erase.mpr ⟨hne, hb⟩) hm
  obtain ⟨b, hb, hm⟩ := hcov x
  exact ⟨x, hu b hb hm ▸ hm, hu⟩

private theorem hitsFrontier {u v : Set X} (hc : IsPreconnected u) (ho : IsOpen v)
    (hi : (u ∩ v).Nonempty) (he : ∃ x ∈ u, x ∉ v) :
    ∃ y ∈ u, y ∈ frontier v := by
  rw [ho.frontier_eq]
  by_contra h
  have hs (y) (hy : y ∈ u) (hn : y ∉ v) : y ∉ closure v :=
    fun hcl => h ⟨y, hy, hcl, hn⟩
  have hcov : u ⊆ v ∪ (closure v)ᶜ := by
    intro y hy
    by_cases hm : y ∈ v
    · exact Or.inl hm
    · exact Or.inr (hs y hy hm)
  obtain ⟨x, hx, hnv⟩ := he
  obtain ⟨y, _, hy, hn⟩ := hc v (closure v)ᶜ ho isClosed_closure.isOpen_compl hcov
    hi ⟨x, hx, hs x hx hnv⟩
  exact hn (subset_closure hy)

private theorem crossing [PreconnectedSpace X] (D : X → Set X)
    (ho : ∀ a, IsOpen (D a)) (hc : ∀ a, a ∈ D a)
    {s t : Finset X} (hs : ∀ x, ∃ a ∈ s, x ∈ D a)
    (ht : t.Nonempty) (h : ∃ b ∈ s, b ∉ t) :
    ∃ a ∈ t, ∃ b ∈ s, b ∉ t ∧ (D a ∩ D b).Nonempty := by
  let U := ⋃ a ∈ t, D a
  let V := ⋃ b ∈ s \ t, D b
  have hU : IsOpen U := isOpen_iUnion fun a => isOpen_iUnion fun _ => ho a
  have hV : IsOpen V := isOpen_iUnion fun a => isOpen_iUnion fun _ => ho a
  have hcov : univ ⊆ U ∪ V := by
    intro x _
    obtain ⟨a, ha, hx⟩ := hs x
    by_cases hm : a ∈ t
    · exact Or.inl (mem_iUnion₂.mpr ⟨a,hm,hx⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨a,Finset.mem_sdiff.mpr ⟨ha,hm⟩,hx⟩)
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb, hbt⟩ := h
  obtain ⟨x, _, hx, hy⟩ := isPreconnected_univ U V hU hV hcov
    ⟨a, mem_univ _, mem_iUnion₂.mpr ⟨a, ha, hc a⟩⟩
    ⟨b, mem_univ _, mem_iUnion₂.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb,hbt⟩, hc b⟩⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hy
  exact ⟨i, hi, j, (Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hj).2, x, hxi, hxj⟩

private def Chained (D : X → Set X) (t : Finset X) : Prop :=
  ∃ (n : ℕ) (f : ℕ → X),
    (∀ i ≤ n, f i ∈ t) ∧ (∀ a ∈ t, ∃ i ≤ n, f i = a) ∧
    (∀ i ≤ n, f i = f 0 → i = 0) ∧
    ∀ k < n, ∃ i ≤ k, ∃ x ∈ D (f i), x ∈ frontier (D (f (k+1)))

private theorem Chained.extend {D : X → Set X} {t : Finset X} (h : Chained D t)
    {a b : X} (ha : a ∈ t) (hb : b ∉ t) (hcross : ∃ x ∈ D a, x ∈ frontier (D b)) :
    Chained D (insert b t) := by
  obtain ⟨n, f, hmem, honto, hfirst, hprev⟩ := h
  let g : ℕ → X := fun i => if i ≤ n then f i else b
  have old (i) (hi : i ≤ n) : g i = f i := by simp [g, hi]
  have last : g (n+1) = b := by simp [g]
  refine ⟨n+1, g, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i ≤ n
    · rw [old i h]
      exact Finset.mem_insert_of_mem (hmem i h)
    · rw [show i = n+1 by omega, last]
      exact Finset.mem_insert_self _ _
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨n+1, le_rfl, last⟩
    obtain ⟨i, hi, he⟩ := honto x hx'
    exact ⟨i, by omega, (old i hi).trans he⟩
  · intro i hi he
    rw [old 0 (Nat.zero_le _)] at he
    by_cases h : i ≤ n
    · exact hfirst i h ((old i h).symm.trans he)
    · rw [show i = n+1 by omega, last] at he
      exact (hb (he.symm ▸ hmem 0 (Nat.zero_le n))).elim
  · intro k hk
    by_cases h : k < n
    · obtain ⟨i, hi, hx⟩ := hprev k h
      refine ⟨i, hi, ?_⟩
      rw [old i (by omega), old (k+1) (by omega)]
      exact hx
    · have he : k = n := by omega
      subst k
      obtain ⟨i, hi, hi'⟩ := honto a ha
      refine ⟨i, hi, ?_⟩
      rw [old i hi, hi', last]
      exact hcross

/-- A maximal chain of disks in an essential cover cannot miss an
index: connectedness gives an overlap and essentiality makes the older
disk intersect the frontier of the new one. -/
private theorem chainCover [ConnectedSpace X] (D : X → Set X)
    (ho : ∀ a, IsOpen (D a)) (hc : ∀ a, a ∈ D a)
    (hp : ∀ a, IsPreconnected (D a))
    {s : Finset X} (hs : ∀ x, ∃ a ∈ s, x ∈ D a)
    (he : ∀ a ∈ s, ∃ x ∈ D a, ∀ b ∈ s, x ∈ D b → b = a) : Chained D s := by
  let family := s.powerset.filter (Chained D)
  have hne : family.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨a, ha, _⟩ := hs x
    refine ⟨{a}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha), ?_⟩⟩
    refine ⟨0, fun _ => a, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
  obtain ⟨t, ht, hmax⟩ := family.exists_max_image Finset.card hne
  obtain ⟨hts, hgood⟩ := Finset.mem_filter.mp ht
  have hsub := Finset.mem_powerset.mp hts
  by_cases eq : t = s
  · exact eq ▸ hgood
  have htne : t.Nonempty := by
    obtain ⟨n, f, hmem, _⟩ := hgood
    exact ⟨f 0, hmem 0 (Nat.zero_le n)⟩
  have hlt : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, eq⟩
  obtain ⟨a, ha, b, hb, hbt, hmeet⟩ :=
    crossing D ho hc hs htne ((Finset.ssubset_iff_of_subset hsub).mp hlt)
  obtain ⟨x, hx, hpriv⟩ := he a (hsub ha)
  have hnot : x ∉ D b := fun hy => hbt ((hpriv b hb hy).symm ▸ ha)
  have hfront := hitsFrontier (hp a) (ho b) hmeet ⟨x, hx, hnot⟩
  have hbig : insert b t ∈ family := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hb hsub), hgood.extend ha hbt hfront⟩
  have hbad := hmax _ hbig
  rw [Finset.card_insert_of_notMem hbt] at hbad
  omega

/-- Ordered coordinate disks for the Poisson replacement construction
in the marking argument (Li–Sheng, proof of Theorem 6.32). The same
coordinate system extends over the closed disk of radius two. -/
theorem orderedUnitCover [ChartedSpace ℂ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : ComplexAtlas X) :
    ∃ (n : ℕ) (d : ℕ → UnitChart X),
      (∀ x, ∃ i ≤ n, x ∈ (d i).inside) ∧
      (∃ x i, ∀ j ≤ n, x ∈ (d j).inside → j = i) ∧
      (∀ k < n, ∃ i ≤ k, ∃ x ∈ (d i).inside, x ∈ frontier (d (k+1)).inside) ∧
      (∀ i ≤ n, ∀ x ∈ (d i).inside,
        AnalyticAt ℂ ((d i).e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) ∧
      (∀ i, closedBall (0 : ℂ) 2 ⊆ (d i).e.target) := by
  choose c hc ha hr using largeDisk h
  let D : X → Set X := fun x => (c x).inside
  have ho (a) : IsOpen (D a) := (c a).inside_open
  obtain ⟨s, hs, he⟩ := essentialCover D ho hc
  obtain ⟨n, f, hm, hf, hu, hp⟩ :=
    chainCover D ho hc (fun a => inside_connected (c a)) hs he
  refine ⟨n, fun i => c (f i), ?_, ?_, hp, fun i _ => ha (f i), fun i => hr (f i)⟩
  · intro x
    obtain ⟨a, has, hx⟩ := hs x
    obtain ⟨i, hi, rfl⟩ := hf a has
    exact ⟨i, hi, hx⟩
  · obtain ⟨x, _, hx⟩ := he _ (hm 0 (Nat.zero_le n))
    exact ⟨x, 0, fun j hj hmem => hu j hj (hx _ (hm j hj) hmem)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
