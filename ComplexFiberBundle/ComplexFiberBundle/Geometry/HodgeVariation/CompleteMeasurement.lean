import Mathlib

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {V W N E : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup N] [NormedSpace ℂ N]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Completing a linear measurement by closing its image in the target. -/
abbrev Measured (t : V →ₗ[ℂ] N) := (LinearMap.range t).topologicalClosure

def measureIn (t : V →ₗ[ℂ] N) : V →ₗ[ℂ] Measured t :=
  t.codRestrict (Measured t) fun v => subset_closure (LinearMap.mem_range_self t v)

theorem dense_measureIn (t : V →ₗ[ℂ] N) : DenseRange (measureIn t) := by
  rw [DenseRange,Subtype.dense_iff,← Set.range_comp]
  exact Set.Subset.rfl

/-- The bounded-sequence test alone forces the operator estimate,
including descent through the kernel of the measurement. -/
theorem norm_bound_of_sequences (t : V →ₗ[ℂ] N) (f : V →ₗ[ℂ] E)
    (hb : ∀ v : ℕ → V, (∀ n, ‖t (v n)‖ ≤ 1) → ∃ C : ℝ, ∀ n, ‖f (v n)‖ ≤ C) :
    ∃ C : ℝ, ∀ v, ‖f v‖ ≤ C * ‖t v‖ := by
  by_contra hn
  push Not at hn
  have hh (n : ℕ) : ∃ x, ‖t x‖ ≤ 1 ∧ ‖f x‖ = (n:ℝ) := by
    obtain ⟨x,hx⟩ := hn n
    have hpos : 0 < ‖f x‖ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)) hx
    let c := (n:ℝ) / ‖f x‖
    have hc : ‖(c:ℂ)‖ = c := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) hpos.le)
    refine ⟨(c:ℂ) • x,?_,?_⟩
    · rw [map_smul,norm_smul,hc]
      change (n:ℝ) / ‖f x‖ * ‖t x‖ ≤ 1
      rw [div_mul_eq_mul_div]
      exact (div_le_one hpos).mpr hx.le
    rw [map_smul,norm_smul,hc]
    exact div_mul_cancel₀ _ hpos.ne'
  choose x hx he using hh
  obtain ⟨C,hC⟩ := hb x hx
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact hn.not_ge ((he n).symm.trans_le (hC n))

variable [CompleteSpace E]

theorem lift_to_measured (t : V →ₗ[ℂ] N) (T : W →ₗ[ℂ] E) (R : V →ₗ[ℂ] W)
    (hb : ∀ v : ℕ → V, (∀ n, ‖t (v n)‖ ≤ 1) → ∃ C : ℝ, ∀ n, ‖T (R (v n))‖ ≤ C) :
    ∃ S : Measured t →L[ℂ] Measured T, ∀ v, S (measureIn t v) = measureIn T (R v) := by
  let : CompleteSpace (Measured T) := (LinearMap.range T).isClosed_topologicalClosure.completeSpace_coe
  let F := (measureIn T).comp R
  have hc : ∃ C : ℝ, ∀ v, ‖F v‖ ≤ C * ‖measureIn t v‖ :=
    norm_bound_of_sequences t (T.comp R) hb
  exact ⟨F.extendOfNorm (measureIn t),fun v => LinearMap.extendOfNorm_eq (f := F) (e := measureIn t)
    (dense_measureIn t) hc v⟩

theorem measured_lift_right_inverse (t : V →ₗ[ℂ] N) (T : W →ₗ[ℂ] E) (R : V →ₗ[ℂ] W)
    (hb : ∀ v : ℕ → V, (∀ n, ‖t (v n)‖ ≤ 1) → ∃ C : ℝ, ∀ n, ‖T (R (v n))‖ ≤ C)
    (D : E →L[ℂ] N) (hd : ∀ v, D (T (R v)) = t v) :
    ∃ S : Measured t →L[ℂ] Measured T,
      (∀ v, S (measureIn t v) = measureIn T (R v)) ∧
      ∀ y : Measured t, D (S y).val = y.val := by
  obtain ⟨S,hS⟩ := lift_to_measured t T R hb
  refine ⟨S,hS,?_⟩
  refine isClosed_property (p := fun y : Measured t => D (S y).val = y.val) (dense_measureIn t) ?_ ?_
  · exact isClosed_eq (D.continuous.comp (continuous_subtype_val.comp S.continuous))
      continuous_subtype_val
  intro v
  rw [hS]
  exact hd v

theorem closure_range_subset (t : V →ₗ[ℂ] N) (T : W →ₗ[ℂ] E) (R : V →ₗ[ℂ] W)
    (hb : ∀ v : ℕ → V, (∀ n, ‖t (v n)‖ ≤ 1) → ∃ C : ℝ, ∀ n, ‖T (R (v n))‖ ≤ C)
    (D : E →L[ℂ] N) (hd : ∀ v, D (T (R v)) = t v) :
    closure (Set.range t) ⊆ Set.range D := by
  obtain ⟨S,_,he⟩ := measured_lift_right_inverse t T R hb D hd
  intro x hx
  exact ⟨(S ⟨x,hx⟩).val,he ⟨x,hx⟩⟩

theorem surjective_of_measured (t : V →ₗ[ℂ] N) (T : W →ₗ[ℂ] E) (R : V →ₗ[ℂ] W)
    (ht : DenseRange t)
    (hb : ∀ v : ℕ → V, (∀ n, ‖t (v n)‖ ≤ 1) → ∃ C : ℝ, ∀ n, ‖T (R (v n))‖ ≤ C)
    (D : E →L[ℂ] N) (hd : ∀ v, D (T (R v)) = t v) : Function.Surjective D :=
  fun x => closure_range_subset t T R hb D hd (ht x)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end