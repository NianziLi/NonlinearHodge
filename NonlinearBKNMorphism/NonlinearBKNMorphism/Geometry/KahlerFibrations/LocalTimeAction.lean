import Mathlib

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {α : Type*} (P : ℝ → α → α) {δ : ℝ}
    (hδ : 0 < δ) (h0 : ∀ y, P 0 y = y)
    (ha : ∀ t u, |t| < δ → |u| < δ → |t+u| < δ → ∀ y, P (t+u) y = P t (P u y))

private theorem divide_small {t : ℝ} (ht : |t| < δ) {m : ℕ} (hm : 0 < m)
    {i : ℕ} (hi : i ≤ m) : |(i:ℝ) * (t / m)| < δ := by
  have h : (i:ℝ) ≤ m := by exact_mod_cast hi
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_div,abs_of_nonneg (show 0 ≤ (m:ℝ) from Nat.cast_nonneg m)]
  calc
    _ ≤ (m:ℝ) * (|t| / m) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = |t| := mul_div_cancel₀ _ (by positivity)
    _ < δ := ht

include h0 ha in
private theorem small_steps {t : ℝ} (ht : |t| < δ) {m : ℕ} (hm : 0 < m) :
    (P (t/m))^[m] = P t := by
  have hstep : |t/(m:ℝ)| < δ := by simpa using divide_small ht hm hm
  have h : ∀ i : ℕ, i ≤ m → (P (t/m))^[i] = P (i * (t/m)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.cast_zero,zero_mul,Function.iterate_zero]
      exact (funext h0).symm
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ,ih (Nat.le_of_succ_le hi),Nat.cast_succ,add_mul,one_mul]
      have h' := divide_small ht hm hi
      rw [Nat.cast_succ,add_mul,one_mul] at h'
      exact (funext (ha _ _ (divide_small ht hm (Nat.le_of_succ_le hi)) hstep h')).symm
  simpa only [mul_div_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)] using h m le_rfl

include h0 ha in
private theorem common_steps {t : ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ht : |t/(m:ℝ)| < δ) (hu : |t/(n:ℝ)| < δ) :
    (P (t/m))^[m] = (P (t/n))^[n] := by
  rw [← small_steps P h0 ha ht hn,← small_steps P h0 ha hu hm,← Function.iterate_mul,
    ← Function.iterate_mul,Nat.mul_comm,show t / (m:ℝ) / n = t / (n:ℝ) / m by ring]

include hδ in
private theorem eventually_small (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ |t / (n:ℝ)| < δ := by
  have ht : Tendsto (fun n : ℕ => t / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact (eventually_gt_atTop 0).and (ht.abs.eventually
    (Iio_mem_nhds (by simpa using hδ)))

include hδ h0 ha in
/-- Uniformly defined local time translations extend to a real action by
    subdividing time. Two subdivisions agree by refining their denominators. -/
theorem exists_global_action :
    ∃ F : ℝ → α → α, (∀ t, |t| < δ → F t = P t) ∧
      (∀ t u y, F (t+u) y = F t (F u y)) ∧
      ∀ t, ∃ m : ℕ, 0 < m ∧ |t/(m:ℝ)| < δ ∧ F t = (P (t/(m:ℝ)))^[m] := by
  choose m hm ht using fun t => (eventually_small hδ t).exists
  let F := fun t => (P (t/m t))^[m t]
  have hf : ∀ t (n : ℕ), 0 < n → |t/(n:ℝ)| < δ → F t = (P (t/n))^[n] :=
    fun t n hn h => common_steps P h0 ha (hm t) hn (ht t) h
  refine ⟨F,fun t h => small_steps P h0 ha h (hm t),?_,fun t => ⟨m t,hm t,ht t,rfl⟩⟩
  intro t u y
  obtain ⟨n,⟨hn,h₁⟩,⟨_,h₂⟩,_,h₃⟩ := ((eventually_small hδ t).and
    ((eventually_small hδ u).and (eventually_small hδ (t+u)))).exists
  rw [hf t n hn h₁,hf u n hn h₂,hf _ n hn h₃,add_div]
  rw [add_div] at h₃
  have e : P (t/n+u/n) = P (t/n) ∘ P (u/n) := funext (ha _ _ h₁ h₂ h₃)
  have hcomm : Function.Commute (P (t/n)) (P (u/n)) := by
    intro z
    rw [← ha _ _ h₁ h₂ h₃,add_comm,ha _ _ h₂ h₁ (by rwa [add_comm])]
  rw [e,hcomm.comp_iterate]
  rfl

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
