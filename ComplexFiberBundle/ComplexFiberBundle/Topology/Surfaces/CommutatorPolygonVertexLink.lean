import ComplexFiberBundle.Topology.Surfaces.CommutatorCornerOrder
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
Li and Sheng, arXiv:2602.13838v3, proof of Lemma 3.23, line 1455.
This supplies the corner-link step for the polygon model of the surface word.
The interval at each vertex runs from the incoming side to the outgoing side.
The coordinate on the resulting circle is the traversal index plus the
interval parameter, taken modulo the number of sides.
-/

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

/-- The outgoing end at i is glued to the incoming end at its successor
in the corner traversal. -/
def cornerIdentification (x y : Side g × I) : Prop :=
  ∃ i : Side g, x = (i,1) ∧ y = (cornerStep i,0)

/-- The quotient of the finite disjoint union of closed corner intervals. -/
def CornerLink (g : ℕ) := Quot (cornerIdentification (g := g))

def cornerClass (x : Side g × I) : CornerLink g :=
  Quot.mk (cornerIdentification (g := g)) x

instance linkTopology (g : ℕ) : TopologicalSpace (CornerLink g) :=
  TopologicalSpace.coinduced (cornerClass (g := g)) inferInstance

theorem cornerClass_join (i : Side g) :
    cornerClass (i,1) = cornerClass (cornerStep i,0) := by
  have h : cornerIdentification (i,1) (cornerStep i,0) := ⟨i,rfl,rfl⟩
  exact Quot.sound h

private theorem cornerClass_surjective (g : ℕ) :
    Function.Surjective (cornerClass (g := g)) := by
  intro q
  change Quot (cornerIdentification (g := g)) at q
  refine Quot.inductionOn q ?_
  intro x
  exact ⟨x,rfl⟩

instance linkCompact (g : ℕ) : CompactSpace (CornerLink g) := by
  have hc : Continuous (cornerClass (g := g)) :=
    continuous_def.mpr (fun _ h => h)
  have h := isCompact_range hc
  rw [(cornerClass_surjective g).range_eq] at h
  exact ⟨h⟩

private abbrev period (g : ℕ) : ℝ := ((4 * g : ℕ) : ℝ)

private theorem period_pos (hg : 1 ≤ g) : 0 < period g := by
  exact Nat.cast_pos.mpr (show 0 < 4 * g by omega)

private theorem period_zero (p : ℝ) :
    (p : AddCircle p) = ((0 : ℝ) : AddCircle p) := by
  have h : p - 0 ∈ AddSubgroup.zmultiples p :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨(1 : ℤ), by simp⟩
  exact QuotientAddGroup.eq_iff_sub_mem.mpr h

private def cornerTime (x : Side g × I) : ℝ :=
  (cornerIndex x.1 : ℝ) + (x.2 : ℝ)

private def phase (x : Side g × I) : AddCircle (period g) :=
  ↑(cornerTime x)

private theorem phase_respects (hg : 1 ≤ g) (x y : Side g × I)
    (h : cornerIdentification x y) : phase x = phase y := by
  obtain ⟨i,rfl,rfl⟩ := h
  change (↑((cornerIndex i : ℝ) + 1) : AddCircle (period g)) =
    (↑((cornerIndex (cornerStep i) : ℝ) + 0) : AddCircle (period g))
  rw [add_zero, ← Nat.cast_succ, cornerIndex_step hg i]
  by_cases hn : cornerIndex i + 1 < 4 * g
  · rw [if_pos hn]
  · have he : Nat.succ (cornerIndex i) = 4 * g := by
      have hl := cornerIndex_lt hg i
      omega
    rw [if_neg hn, Nat.cast_zero, he]
    exact period_zero (period g)

private def around (hg : 1 ≤ g) : CornerLink g → AddCircle (period g) :=
  Quot.lift (phase (g := g)) (phase_respects hg)

private theorem around_continuous (hg : 1 ≤ g) : Continuous (around hg) := by
  have hi : Continuous (fun i : Side g => (cornerIndex i : ℝ)) :=
    continuous_of_discreteTopology
  have hl : Continuous (fun x : Side g × I => (cornerIndex x.1 : ℝ)) :=
    hi.comp continuous_fst
  have hr : Continuous (fun x : Side g × I => (x.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous (cornerTime (g := g)) := hl.add hr
  have hc : Continuous (fun x : ℝ => (x : AddCircle (period g))) :=
    continuous_def.mpr (fun _ h => h)
  have hp : Continuous (phase (g := g)) := hc.comp ht
  apply continuous_def.mpr
  intro U hU
  exact hU.preimage hp

/-- Replace every final endpoint by the initial endpoint of the next interval. -/
private theorem representative (q : CornerLink g) :
    ∃ (i : Side g) (t : I), (t : ℝ) < 1 ∧ cornerClass (i,t) = q := by
  obtain ⟨⟨i,t⟩,rfl⟩ := cornerClass_surjective g q
  rcases lt_or_eq_of_le t.2.2 with h | h
  · exact ⟨i,t,h,rfl⟩
  · have ht : t = (1 : I) := Subtype.ext h
    subst t
    exact ⟨cornerStep i,0,(zero_lt_one : (0 : ℝ) < 1),(cornerClass_join i).symm⟩

private theorem cornerTime_mem (hg : 1 ≤ g) (i : Side g) (t : I)
    (ht : (t : ℝ) < 1) : cornerTime (i,t) ∈ Set.Ico 0 (0 + period g) := by
  have hl : cornerIndex i + 1 ≤ 4 * g := cornerIndex_lt hg i
  have hb : ((cornerIndex i + 1 : ℕ) : ℝ) ≤ period g := Nat.cast_le.mpr hl
  rw [Nat.cast_succ] at hb
  change 0 ≤ (cornerIndex i : ℝ) + (t : ℝ) ∧
    (cornerIndex i : ℝ) + (t : ℝ) < 0 + period g
  refine ⟨add_nonneg (Nat.cast_nonneg _) t.2.1,?_⟩
  linarith only [hb,ht]

private theorem equal_intervals {i j : Side g} {s t : I}
    (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (h : cornerTime (i,s) = cornerTime (j,t)) : (i,s) = (j,t) := by
  change (cornerIndex i : ℝ) + (s : ℝ) = (cornerIndex j : ℝ) + (t : ℝ) at h
  have he : cornerIndex i = cornerIndex j := by
    rcases lt_trichotomy (cornerIndex i) (cornerIndex j) with hl | he | hl
    · have hn : cornerIndex i + 1 ≤ cornerIndex j := hl
      have hh : ((cornerIndex i + 1 : ℕ) : ℝ) ≤ (cornerIndex j : ℝ) :=
        Nat.cast_le.mpr hn
      rw [Nat.cast_succ] at hh
      exfalso
      linarith only [hh,h,hs,t.2.1]
    · exact he
    · have hn : cornerIndex j + 1 ≤ cornerIndex i := hl
      have hh : ((cornerIndex j + 1 : ℕ) : ℝ) ≤ (cornerIndex i : ℝ) :=
        Nat.cast_le.mpr hn
      rw [Nat.cast_succ] at hh
      exfalso
      linarith only [hh,h,ht,s.2.1]
  have hij : i = j := cornerIndex_injective he
  subst j
  exact Prod.ext rfl (Subtype.ext (add_left_cancel h))

private theorem around_injective (hg : 1 ≤ g) : Function.Injective (around hg) := by
  letI : Fact (0 < period g) := ⟨period_pos hg⟩
  intro x y h
  obtain ⟨i,s,hs,rfl⟩ := representative x
  obtain ⟨j,t,ht,rfl⟩ := representative y
  change (↑(cornerTime (i,s)) : AddCircle (period g)) =
    (↑(cornerTime (j,t)) : AddCircle (period g)) at h
  have he := congrArg (AddCircle.equivIco (period g) 0) h
  rw [AddCircle.equivIco_coe_eq (cornerTime_mem hg i s hs),
    AddCircle.equivIco_coe_eq (cornerTime_mem hg j t ht)] at he
  have hm : cornerTime (i,s) = cornerTime (j,t) := congrArg Subtype.val he
  exact congrArg (cornerClass (g := g)) (equal_intervals hs ht hm)

private theorem around_surjective (hg : 1 ≤ g) : Function.Surjective (around hg) := by
  letI : Fact (0 < period g) := ⟨period_pos hg⟩
  intro y
  let x : ℝ := (AddCircle.equivIco (period g) 0 y).1
  have hx0 : 0 ≤ x := (AddCircle.equivIco (period g) 0 y).2.1
  have hx1 : x < 0 + period g := (AddCircle.equivIco (period g) 0 y).2.2
  rw [zero_add] at hx1
  have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk : ⌊x⌋₊ < 4 * g := by
    have h : (⌊x⌋₊ : ℝ) < ((4 * g : ℕ) : ℝ) := lt_of_le_of_lt hf hx1
    exact Nat.cast_lt.mp h
  obtain ⟨i,hi⟩ := cornerIndex_exists (g := g) ⌊x⌋₊ hk
  let t : I := ⟨x - (⌊x⌋₊ : ℝ), sub_nonneg.mpr hf, by linarith only [hn]⟩
  refine ⟨cornerClass (i,t),?_⟩
  have he : cornerTime (i,t) = x := by
    change (cornerIndex i : ℝ) + (x - (⌊x⌋₊ : ℝ)) = x
    rw [hi, add_comm, sub_add_cancel]
  change (↑(cornerTime (i,t)) : AddCircle (period g)) = y
  rw [he]
  exact AddCircle.coe_equivIco (p := period g) (a := 0) (y := y)

/-- The additive circle of circumference 4g normalizes to the complex unit circle. -/
theorem cornerLink_circle (hg : 1 ≤ g) : Nonempty (CornerLink g ≃ₜ Circle) := by
  letI : Fact (0 < period g) := ⟨period_pos hg⟩
  let c : AddCircle (period g) ≃ₜ Circle :=
    AddCircle.homeomorphCircle (T := period g) (ne_of_gt (period_pos hg))
  let e : CornerLink g ≃ Circle :=
    (Equiv.ofBijective (around hg) ⟨around_injective hg,around_surjective hg⟩).trans
      c.toEquiv
  have hc : Continuous e := c.continuous.comp (around_continuous hg)
  exact ⟨Continuous.homeoOfEquivCompactToT2 hc⟩

/-- For the cyclically indexed affine boundary sides of the polygon, all
vertices have one image and the corner link is homeomorphic to the circle.
Convexity and positive orientation supply these boundary parametrizations.
The two conclusions use only their affine formula and cyclic indexing. -/
theorem vertexLink (hg : 1 ≤ g) {P : Set ℂ}
    (p : Side g → ↥(frontier P)) (e : Side g → I → ↥(frontier P))
    (he : ∀ (i : Side g) (t : I), (e i t).1 =
      ((1 : ℝ) - (t : ℝ)) • (p i).1 + (t : ℝ) • (p (nextSide i)).1) :
    (∀ i j : Side g, Quot.mk (sideIdentification e) (p i) =
      Quot.mk (sideIdentification e) (p j)) ∧
    Nonempty (CornerLink g ≃ₜ Circle) := by
  constructor
  · refine vertexImages hg p e ?_ ?_
    · intro i
      apply Subtype.ext
      rw [he]
      change ((1 : ℝ) - 0) • (p i).1 + (0 : ℝ) • (p (nextSide i)).1 = (p i).1
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · intro i
      apply Subtype.ext
      rw [he]
      change ((1 : ℝ) - 1) • (p i).1 + (1 : ℝ) • (p (nextSide i)).1 =
        (p (nextSide i)).1
      rw [sub_self, zero_smul, one_smul, zero_add]
  · exact cornerLink_circle hg

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
