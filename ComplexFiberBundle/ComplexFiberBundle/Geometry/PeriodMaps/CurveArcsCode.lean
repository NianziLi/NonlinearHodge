import ComplexFiberBundle.Geometry.PeriodMaps.CurveColumns
namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open scoped Topology
open Filter

universe u v w
variable {X : Type u} [TopologicalSpace X]
variable {m : ℕ}


variable {A : Type v} [AddCommGroup A]

/-- Data along a closed arc of a pairwise overlap, traversed from a junction. -/
structure SignedArc (K : Fin m → Set X) (Ends : Fin m → Fin m → X → ℝ → Prop)
    (i j : Fin m) (p : Junction K) where
  sign : ℝ
  q : Junction K
  B : Set X
  sign_unit : sign = 1 ∨ sign = -1
  distinct : q ≠ p
  origin : Ends i j p.val sign
  opposite : Ends i j q.val (-sign)
  left : p.val ∈ B
  right : q.val ∈ B
  sub : B ⊆ K i ∩ K j
  conn : IsPreconnected B
  closed : IsClosed B
  relOpen : ∀ z ∈ B, ∀ᶠ w in 𝓝 z, w ∈ K i ∩ K j → w ∈ B
  unique : ∀ z ∈ B, z ∈ regionTriplePoints K → z = p.val ∨ z = q.val
  orient : ∀ z ∈ B, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → Ends i j z τ →
    (z = p.val ∧ τ = sign) ∨ (z = q.val ∧ τ = -sign)

/-- A finite collection of oriented junctions and the local potential differences. -/
structure OverlapAtlas (X : Type u) [TopologicalSpace X] (m : ℕ) (A : Type v) [AddCommGroup A] where
  K : Fin m → Set X
  closed : ∀ i, IsClosed (K i)
  finite : (regionTriplePoints K).Finite
  w : Fin m → X → A
  near : ∀ i j x, x ∈ K i → x ∈ K j →
    ∀ᶠ y in 𝓝 x, w i y - w j y = w i x - w j x
  Ends : Fin m → Fin m → X → ℝ → Prop
  pair : ∀ i j (p : Junction K), i < j → p.val ∈ K i ∩ K j →
    SignedArc K Ends i j p
  only : ∀ (p : Junction K) i j k, i < j → j < k →
    p.val ∈ K i → p.val ∈ K j → p.val ∈ K k →
    ∀ l, p.val ∈ K l → l = i ∨ l = j ∨ l = k
  triple : ∀ (p : Junction K) i j k, i < j → j < k →
    p.val ∈ K i → p.val ∈ K j → p.val ∈ K k →
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Ends i j p.val σ ∧
      Ends i k p.val (-σ) ∧ Ends j k p.val σ

namespace OverlapAtlas
variable (D : OverlapAtlas X m A)

/-- Distinct arcs on the same circle are distinguished by the junctions
they contain. The parts with no junctions need only remember the value
of the difference of primitives. -/
abbrev Edge := Fin m × Fin m × (Junction D.K → Prop) × A

def code (i j : Fin m) (x : X) : D.Edge :=
  (i,j,(fun p => ∃ (h : i < j) (hp : p.val ∈ D.K i ∩ D.K j), x ∈ (D.pair i j p h hp).B),
   D.w i x - D.w j x)

theorem code_near (i j : Fin m) (x : X) (hi : x ∈ D.K i) (hj : x ∈ D.K j) :
    ∀ᶠ y in 𝓝 x, y ∈ D.K i → y ∈ D.K j → D.code i j y = D.code i j x := by
  classical
  let _ : Fintype (Junction D.K) := D.finite.fintype
  have h : ∀ᶠ y in 𝓝 x, ∀ p : Junction D.K, ∀ (h : i < j) (hp : p.val ∈ D.K i ∩ D.K j),
      y ∈ D.K i → y ∈ D.K j →
      (y ∈ (D.pair i j p h hp).B ↔ x ∈ (D.pair i j p h hp).B) := by
    apply Filter.eventually_all.mpr
    intro p
    by_cases hv : i < j ∧ p.val ∈ D.K i ∩ D.K j
    · let a := D.pair i j p hv.1 hv.2
      by_cases hx : x ∈ a.B
      · filter_upwards [a.relOpen x hx] with y hy
        exact fun _ _ hyi hyj => iff_of_true (hy ⟨hyi,hyj⟩) hx
      · filter_upwards [a.closed.isOpen_compl.mem_nhds hx] with y hy
        exact fun _ _ _ _ => iff_of_false hy hx
    · exact Filter.Eventually.of_forall fun _ h hp => (hv ⟨h,hp⟩).elim
  filter_upwards [h,D.near i j x hi hj] with y hy hd
  intro hyi hyj
  unfold code
  rw [hd]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext p
  exact propext (exists_congr fun hh => exists_congr fun hp => hy p hh hp hyi hyj)

theorem code_pair {i j : Fin m} {p : Junction D.K} (hij : i < j)
    (hp : p.val ∈ D.K i ∩ D.K j) :
    let a := D.pair i j p hij hp
    D.code i j a.q.val = D.code i j p.val := by
  let a := D.pair i j p hij hp
  refine a.conn.induction₂ (fun x y => D.code i j x = D.code i j y) ?_
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) a.right a.left
  intro x hx
  have ha := a.sub hx
  filter_upwards [(D.code_near i j x ha.1 ha.2).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hB
  exact (hy (a.sub hB).1 (a.sub hB).2).symm

theorem code_detects {i j : Fin m} {p : Junction D.K} (hij : i < j)
    (hp : p.val ∈ D.K i ∩ D.K j) (x : X) (he : D.code i j x = D.code i j p.val) :
    x ∈ (D.pair i j p hij hp).B := by
  have h := congrArg (fun e : D.Edge => e.2.2.1 p) he
  have hx : (D.code i j x).2.2.1 p := h.symm ▸
    (show (D.code i j p.val).2.2.1 p from ⟨hij,hp,(D.pair i j p hij hp).left⟩)
  obtain ⟨_,_,hb⟩ := hx
  exact hb

/-- All labels occurring on actual overlaps form a finite set by compactness. -/
theorem finite_codes [CompactSpace X] :
    (⋃ i : Fin m, ⋃ j : Fin m, D.code i j '' (D.K i ∩ D.K j)).Finite := by
  classical
  apply Set.finite_iUnion
  intro i
  apply Set.finite_iUnion
  intro j
  let B := D.K i ∩ D.K j
  have H : IsCompact B := ((D.closed i).inter (D.closed j)).isCompact
  have h : ∀ x : B, ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧
      ∀ y ∈ V, y ∈ B → D.code i j y = D.code i j x.val := by
    intro x
    obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp
      (D.code_near i j x.val x.property.1 x.property.2)
    exact ⟨V,ho,hx,fun y hy hb => hV hy hb.1 hb.2⟩
  choose V hV hmem hconst using h
  have hcov : B ⊆ ⋃ x : B, V x := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := H.elim_finite_subcover V hV hcov
  apply (s.finite_toSet.image (fun x : B => D.code i j x.val)).subset
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hxs,hyx⟩ := Set.mem_iUnion.mp hx
  exact ⟨x,hxs,(hconst x y hyx hy).symm⟩

def read [CompactSpace X] : (D.Edge → ℤ) →+ A where
  toFun z := ∑ e ∈ D.finite_codes.toFinset, z e • e.2.2.2
  map_zero' := by simp
  map_add' := by
    intro a b
    simp [add_smul, Finset.sum_add_distrib]

theorem read_flag [CompactSpace X] (i j : Fin m) (x : X) (hi : x ∈ D.K i)
    (hj : x ∈ D.K j) :
    D.read (flag (D.code i j x)) = D.w i x - D.w j x := by
  classical
  change ∑ e ∈ D.finite_codes.toFinset, flag (D.code i j x) e • e.2.2.2 = _
  rw [Finset.sum_eq_single (D.code i j x)]
  · rw [flag_same,one_smul]
    rfl
  · intro e _ he
    rw [flag_miss he,zero_smul]
  · intro he
    apply False.elim
    apply he
    exact D.finite_codes.mem_toFinset.mpr (Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨j,x,⟨hi,hj⟩,rfl⟩⟩)

theorem read_vector [CompactSpace X] (i j : Fin m) (x : X) (hi : x ∈ D.K i)
    (hj : x ∈ D.K j) :
    D.read (orientedVector D.code i j x) = D.w i x - D.w j x := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [orientedVector_pos _ hij, D.read_flag _ _ _ hi hj]
  · simp [orientedVector]
  · rw [orientedVector_swap _ j i, orientedVector_pos _ hji, map_neg,
      D.read_flag _ _ _ hj hi, neg_sub]

theorem vector_near (i j : Fin m) (x : X) (hi : x ∈ D.K i) (hj : x ∈ D.K j) :
    ∀ᶠ y in 𝓝 x, y ∈ D.K i → y ∈ D.K j →
      orientedVector D.code i j y = orientedVector D.code i j x := by
  filter_upwards [D.code_near i j x hi hj,D.code_near j i x hj hi] with y hy hy'
  intro hyi hyj
  unfold orientedVector
  rw [hy hyi hyj,hy' hyj hyi]
end OverlapAtlas

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
