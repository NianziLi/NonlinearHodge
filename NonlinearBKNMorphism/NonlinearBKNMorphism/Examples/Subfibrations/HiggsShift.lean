import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverting a positive shift of the weighted Poisson equation

For a compact surface one takes the Banach space of continuous real
functions, the subspace of smooth functions and the normalized weighted
mean. The argument also works in a Banach space with a distinguished
constant vector. Only the limit regularity assumption passes from the
ambient space back to the smooth subspace.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Data for `Solve u f`, interpreted as Δu = Qf. The unshifted equation
is solved only for mean-zero data. At positive shifts the bound applies
to existing solutions. The regularity test concerns a convergent sequence
of smooth functions with a fixed linear recurrence. -/
structure ShiftData (A : Submodule ℝ E) (e : E) (L : E →ₗ[ℝ] ℝ)
    (Solve : E → E → Prop) : Prop where
  one : e ∈ A
  normalized : L e = 1
  constant : ∀ c : ℝ, Solve (c • e) 0
  add : ∀ {u v f g}, Solve u f → Solve v g → Solve (u+v) (f+g)
  poisson : ∃ C : ℝ, 0 < C ∧ ∀ f ∈ A, L f = 0 →
    ∃ u ∈ A, L u = 0 ∧ Solve u f ∧ ‖u‖ ≤ C * ‖f‖
  estimate : ∀ a : ℝ, 0 < a → ∀ u ∈ A, ∀ f ∈ A,
    Solve u (a • u + f) → ‖u‖ ≤ ‖f‖ / a
  limit : ∀ a b : ℝ, 0 ≤ a → 0 < b → ∀ f ∈ A, ∀ (v : ℕ → E) (u : E),
    (∀ n, v n ∈ A) → Tendsto v atTop (𝓝 u) →
    (∀ n, Solve (v (n+1)) (a • v (n+1) + b • v n + f)) →
    u ∈ A ∧ Solve u ((a+b) • u + f)

namespace ShiftData

variable [CompleteSpace E] {A : Submodule ℝ E} {e : E} {L : E →ₗ[ℝ] ℝ}
    {Solve : E → E → Prop} (h : ShiftData A e L Solve)

include h in
/-- A right inverse on a subspace with bound C permits a shift by b
when Cb < 1. The right inverse need not be given as a linear operator. -/
theorem increase {D : Submodule ℝ E} (hD : D ≤ A) {a b C : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hC : 0 < C) (hsmall : C*b < 1)
    (inv : ∀ g ∈ D, ∃ u ∈ D, Solve u (a • u + g) ∧ ‖u‖ ≤ C * ‖g‖)
    {f : E} (hf : f ∈ D) : ∃ u ∈ A, Solve u ((a+b) • u + f) := by
  have right (g : D) : ∃ u : D, Solve u (a • (u : E) + g) ∧ ‖(u : E)‖ ≤ C * ‖(g : E)‖ := by
    obtain ⟨u,hu,hs,he⟩ := inv g g.property
    exact ⟨⟨u,hu⟩,hs,he⟩
  choose T hT using right
  let q : ℕ → D := Nat.rec (T ⟨f,hf⟩) (fun _ u => T (b • u))
  let d : ℕ → E := fun n => (q n).val
  let v : ℕ → E := fun n => ∑ i ∈ Finset.range n, d i
  have hv (n : ℕ) : v (n+1) = v n + d n := Finset.sum_range_succ d n
  have hm (n : ℕ) : v n ∈ A :=
    hD (D.sum_mem (fun i _ => (q i).property))
  have hs (n : ℕ) : Solve (v (n+1)) (a • v (n+1) + b • v n + f) := by
    induction n with
    | zero =>
      rw [hv,show v 0 = 0 from Finset.sum_range_zero d,zero_add,smul_zero,add_zero]
      exact (hT ⟨f,hf⟩).1
    | succ n ih =>
      have hq : Solve (d (n+1)) (a • d (n+1) + b • d n) := (hT (b • q n)).1
      rw [hv (n+1)]
      have he : a • (v (n+1) + d (n+1)) + b • v (n+1) + f =
          (a • v (n+1) + b • v n + f) + (a • d (n+1) + b • d n) := by
        rw [hv n,smul_add,smul_add b]
        abel
      rw [he]
      exact h.add ih hq
  have hgeom (n : ℕ) : ‖d n‖ ≤ ‖d 0‖ * (C*b)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnd : ‖d (n+1)‖ ≤ C * ‖b • d n‖ := (hT (b • q n)).2
      rw [norm_smul,Real.norm_of_nonneg hb.le,← mul_assoc] at hnd
      rw [pow_succ,← mul_assoc,mul_comm _ (C*b)]
      exact hnd.trans (mul_le_mul_of_nonneg_left ih (mul_pos hC hb).le)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (cauchy_series_of_le_geometric hsmall hgeom)
  exact ⟨u,h.limit a b ha hb f (hD hf) v u hm hu hs⟩

include h in
/-- Small positive shifts are inverted by first subtracting the mean.
A constant solution restores the missing scalar component. -/
theorem initially :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → C*a < 1 →
      ∀ f ∈ A, ∃ u ∈ A, Solve u (a • u + f) := by
  obtain ⟨C,hC,hP⟩ := h.poisson
  refine ⟨C,hC,?_⟩
  intro a ha hsmall f hf
  let D := A ⊓ LinearMap.ker L
  have hD : D ≤ A := inf_le_left
  have inv : ∀ g ∈ D, ∃ u ∈ D, Solve u ((0:ℝ) • u + g) ∧ ‖u‖ ≤ C * ‖g‖ := by
    intro g hg
    obtain ⟨u,hu,hz,hs,he⟩ := hP g hg.1 hg.2
    exact ⟨u,⟨hu,hz⟩,by simpa using hs,he⟩
  have hcenter : f - L f • e ∈ D := by
    refine ⟨A.sub_mem hf (A.smul_mem _ h.one),?_⟩
    change L (f - L f • e) = 0
    rw [map_sub,map_smul,h.normalized,smul_eq_mul,mul_one,sub_self]
  obtain ⟨u,hu,hs⟩ := h.increase hD le_rfl ha hC hsmall inv hcenter
  rw [zero_add] at hs
  let c := -L f / a
  have he : a • (u + c • e) + f = a • u + (f - L f • e) + 0 := by
    have hm : a * c = -L f := by
      unfold c
      field_simp
    rw [smul_add,smul_smul,hm,neg_smul]
    abel
  exact ⟨u + c • e,A.add_mem hu (A.smul_mem c h.one),he.symm ▸ h.add hs (h.constant c)⟩

include h in
/-- At a positive shift a the a priori bound permits any increment
strictly between zero and a. -/
theorem continue_shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (inv : ∀ g ∈ A, ∃ u ∈ A, Solve u (a • u + g)) :
    ∀ f ∈ A, ∃ u ∈ A, Solve u ((a+b) • u + f) := by
  have hi : a⁻¹ * b < 1 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ ha,one_mul]
    exact hba
  intro f hf
  refine h.increase le_rfl ha.le hb (inv_pos.mpr ha) hi ?_ hf
  intro g hg
  obtain ⟨u,hu,hs⟩ := inv g hg
  exact ⟨u,hu,hs,by rw [← div_eq_inv_mul]; exact h.estimate a ha u hu g hg hs⟩

include h in
/-- Every positive shift admits a smooth solution for every smooth
right hand side. No completeness of the smooth subspace is used. -/
theorem exists_shifted {a : ℝ} {f : E} (ha : 0 < a) (hf : f ∈ A) :
    ∃ u ∈ A, Solve u (a • u + f) := by
  obtain ⟨C,hC,hinit⟩ := h.initially
  have grow (n : ℕ) : ∀ x : ℝ, 0 < x → C*x*(2/3)^n < 1 →
      ∀ g ∈ A, ∃ u ∈ A, Solve u (x • u + g) := by
    induction n with
    | zero =>
      intro x hx hx'
      exact hinit x hx (by simpa using hx')
    | succ n ih =>
      intro x hx hx'
      have hsmall : C*(2*x/3)*(2/3)^n < 1 := by
        rw [pow_succ] at hx'
        convert hx' using 1
        ring
      have hstep := h.continue_shift (a := 2*x/3) (b := x/3)
        (by linarith) (by linarith) (by linarith) (ih _ (by linarith) hsmall)
      rwa [show 2*x/3 + x/3 = x by ring] at hstep
  have ht : Tendsto (fun n : ℕ => C*a*(2/3)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).const_mul (C*a)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  exact grow n a ha hn f hf

end ShiftData
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
