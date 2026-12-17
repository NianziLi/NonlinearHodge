import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Continuation of horizontal lifts over a compact path -/

noncomputable section
open Set Filter Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.ProperHorizontalLift

variable {E H X S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
variable (π : X → S) (γ : ℝ → S) (v : (t : ℝ) → (x : X) → ℝ →L[ℝ] TangentSpace I x)

/-- A lift on a closed time interval with its prescribed horizontal derivative.
For a connection v is the horizontal lift of the velocity of γ. -/
def LiftTo (a b : ℝ) (x : X) : Prop :=
  ∃ c : ℝ → X, c a = x ∧ ∀ t ∈ Icc a b, π (c t) = γ t ∧
    HasMFDerivWithinAt 𝓘(ℝ,ℝ) I c (Icc a b) t (v t (c t))

theorem liftTo_trans {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    {x : X} (h : LiftTo π γ v a b x)
    (k : ∀ y : X, π y = γ b → LiftTo π γ v b d y) : LiftTo π γ v a d x := by
  classical
  obtain ⟨c, hc, left⟩ := h
  obtain ⟨e, he, right⟩ := k (c b) (left b ⟨hab, le_rfl⟩).1
  let z (t : ℝ) := if t ≤ b then c t else e t
  have hleft : EqOn z c (Icc a b) := fun t ht => if_pos ht.2
  have hright : EqOn z e (Icc b d) := by
    intro t ht
    rcases ht.1.eq_or_lt with hbt | hbt
    · subst t
      exact (if_pos le_rfl).trans he.symm
    · exact if_neg (not_le.mpr hbt)
  have dl (t : ℝ) (ht : t ∈ Icc a b) :
      HasMFDerivWithinAt 𝓘(ℝ,ℝ) I z (Icc a b) t (v t (z t)) := by
    rw [hleft ht]
    exact (left t ht).2.congr_mono (fun y hy => hleft hy) (hleft ht) Subset.rfl
  have dr (t : ℝ) (ht : t ∈ Icc b d) :
      HasMFDerivWithinAt 𝓘(ℝ,ℝ) I z (Icc b d) t (v t (z t)) := by
    rw [hright ht]
    exact (right t ht).2.congr_mono (fun y hy => hright hy) (hright ht) Subset.rfl
  refine ⟨z, (hleft ⟨le_rfl,hab⟩).trans hc, ?_⟩
  intro t ht
  constructor
  · rcases Icc_subset_Icc_union_Icc (b := b) ht with hl | hr
    · rw [hleft hl]; exact (left t hl).1
    · rw [hright hr]; exact (right t hr).1
  · rcases lt_trichotomy t b with hlt | rfl | hgt
    · apply (dl t ⟨ht.1,hlt.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with u hu hv
      exact ⟨hu.1,hv.le⟩
    · rw [← Icc_union_Icc_eq_Icc hab hbd]
      exact (dl t ⟨hab,le_rfl⟩).union (dr t ⟨le_rfl,hbd⟩)
    · apply (dr t ⟨hgt.le,ht.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with u hu hv
      exact ⟨hv.le,hu.2⟩

/-- The initial data along the specified path on the compact time interval. -/
def pathGraph : Set (ℝ × X) := {q | q.1 ∈ Icc 0 1 ∧ π q.2 = γ q.1}

theorem compact_pathGraph [TopologicalSpace S] [T2Space S] (hp : IsProperMap π)
    (hg : Continuous γ) : IsCompact (pathGraph π γ) := by
  let box := (Icc (0 : ℝ) 1) ×ˢ (π ⁻¹' (γ '' Icc 0 1))
  have hbox : IsCompact box := isCompact_Icc.prod (hp.isCompact_preimage (isCompact_Icc.image hg))
  have eq : pathGraph π γ = box ∩ {q : ℝ × X | π q.2 = γ q.1} := by
    ext q
    constructor
    · rintro ⟨ht,hq⟩
      exact ⟨⟨ht, q.1, ht, hq.symm⟩, hq⟩
    · rintro ⟨⟨ht,_⟩,hq⟩; exact ⟨ht,hq⟩
  rw [eq]
  exact hbox.inter_right (isClosed_eq (hp.continuous.comp continuous_snd) (hg.comp continuous_fst))

/-- A local flow has a positive lifespan common to nearby initial
conditions on the path graph. Only short forward segments are required. -/
def LocalHorizontalExistence : Prop :=
  ∀ q ∈ pathGraph π γ, ∃ N ∈ 𝓝[pathGraph π γ] q,
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ N, ∀ t ∈ Icc r.1 (r.1 + ε),
      t ≤ 1 → LiftTo π γ v r.1 t r.2

theorem uniform_time_of_compact (hc : IsCompact (pathGraph π γ))
    (loc : LocalHorizontalExistence π γ v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ pathGraph π γ, ∀ t ∈ Icc r.1 (r.1 + ε),
      t ≤ 1 → LiftTo π γ v r.1 t r.2 := by
  apply hc.induction_on (p := fun U => ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ U, ∀ t ∈ Icc r.1 (r.1 + ε),
      t ≤ 1 → LiftTo π γ v r.1 t r.2)
  · exact ⟨1, zero_lt_one, by simp⟩
  · rintro U W h ⟨a,ha,H⟩
    exact ⟨a,ha,fun r hr => H r (h hr)⟩
  · rintro U W ⟨a,ha,A⟩ ⟨b,hb,B⟩
    refine ⟨min a b, lt_min ha hb, ?_⟩
    rintro r (hr | hr) t ht
    · exact A r hr t ⟨ht.1,ht.2.trans (add_le_add_right (min_le_left ..) _)⟩
    · exact B r hr t ⟨ht.1,ht.2.trans (add_le_add_right (min_le_right ..) _)⟩
  · exact loc

/-- Compactness and local horizontal existence give a horizontal lift over
the whole closed unit interval. Subdivision uses one positive time step
for all initial conditions, including those reached by previous segments. -/
theorem complete_of_compact (hc : IsCompact (pathGraph π γ))
    (loc : LocalHorizontalExistence π γ v) (x : X) (hx : π x = γ 0) :
    LiftTo π γ v 0 1 x := by
  obtain ⟨ε, hε, sol⟩ := uniform_time_of_compact π γ v hc loc
  let t (n : ℕ) : ℝ := min ((n : ℝ) * ε) 1
  have bound (n : ℕ) : t n ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (mul_nonneg (Nat.cast_nonneg _) hε.le) zero_le_one, min_le_right ..⟩
  have next (n : ℕ) : t (n+1) ∈ Icc (t n) (t n + ε) := by
    dsimp [t]
    rw [Nat.cast_add_one, add_mul, one_mul]
    refine ⟨min_le_min_right _ (le_add_of_nonneg_right hε.le), ?_⟩
    by_cases h : (n:ℝ) * ε ≤ 1
    · rw [min_eq_left h]
      exact min_le_left .. 
    · rw [min_eq_right (le_of_not_ge h)]
      exact (min_le_right ..).trans (le_add_of_nonneg_right hε.le)
  have reach (n : ℕ) : LiftTo π γ v 0 (t n) x := by
    induction n with
    | zero =>
      have hs := sol (0,x) ⟨⟨le_rfl,zero_le_one⟩,hx⟩ 0
        ⟨le_rfl, by simpa using hε.le⟩ zero_le_one
      simpa [t] using hs
    | succ n ih =>
      apply liftTo_trans π γ v (bound n).1 (next n).1 ih
      intro y hy
      exact sol (t n,y) ⟨bound n,hy⟩ _ (next n) (bound _).2
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / ε)
  have last : t n = 1 := min_eq_right ((div_le_iff₀ hε).mp hn)
  exact last ▸ reach n

theorem complete_of_proper [TopologicalSpace S] [T2Space S]
    (hp : IsProperMap π) (hg : Continuous γ)
    (loc : LocalHorizontalExistence π γ v) (x : X) (hx : π x = γ 0) :
    LiftTo π γ v 0 1 x :=
  complete_of_compact π γ v (compact_pathGraph π γ hp hg) loc x hx

end NonlinearHodge.PaperGeometry.ProperHorizontalLift
