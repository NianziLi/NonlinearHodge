import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded resolvent iterations for the scalar exponential equation

A shifted linear solver with the maximum estimate suffices. On a large
closed interval the residual after subtracting the shift has Lipschitz
constant strictly smaller than the shift. The iterates stay in the
prescribed submodule and converge in the ambient uniform norm.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter
open scoped Topology ContinuousMap

variable {S : Type*} [TopologicalSpace S]

def expContinuous (f : C(S,ℝ)) : C(S,ℝ) :=
  ⟨fun x => Real.exp (f x),Real.continuous_exp.comp f.continuous⟩

@[simp] theorem expContinuous_apply (f : C(S,ℝ)) (x : S) :
    expContinuous f x = Real.exp (f x) := rfl

private def residual (α β a p x : ℝ) := α * Real.exp (2 * (p + x)) - β - a * x

private theorem tangent_lower_bound {α : ℝ} (hα : 0 < α) (p x y : ℝ) :
    (2 * α * Real.exp (2 * (p + x))) * (y - x) ≤
      α * Real.exp (2 * (p + y)) - α * Real.exp (2 * (p + x)) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * (y - x)))
    (Real.exp_pos (2 * (p + x))).le
  rw [← Real.exp_add,show 2 * (p + x) + 2 * (y - x) = 2 * (p + y) by ring] at h
  linarith only [mul_le_mul_of_nonneg_left h hα.le]

private theorem residual_bounds {M α β : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hβ : 0 < β) :
    ∃ R a k : ℝ, 0 ≤ R ∧ 0 < a ∧ 0 ≤ k ∧ k < a ∧
      ∀ p : ℝ, |p| ≤ M → ∀ x : ℝ, |x| ≤ R →
        |residual α β a p x| ≤ a * R ∧
        ∀ y : ℝ, |y| ≤ R → |residual α β a p x - residual α β a p y| ≤ k * |x - y| := by
  let t := Real.log (β / α)
  let R := M + |t| / 2
  have hR : 0 ≤ R := add_nonneg hM (div_nonneg (abs_nonneg t) (by norm_num))
  let a := 2 * α * Real.exp (2 * (M + R))
  let d := 2 * α * Real.exp (2 * (-M - R))
  have h2 : 0 < 2 * α := mul_pos (by norm_num) hα
  have ha : 0 < a := mul_pos h2 (Real.exp_pos _)
  have hd : 0 < d := mul_pos h2 (Real.exp_pos _)
  have hda : d ≤ a := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h2.le
  refine ⟨R,a,a-d,hR,ha,sub_nonneg.mpr hda,sub_lt_self _ hd,?_⟩
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  let f := residual α β a p
  have diff (x y : ℝ) (hx : -R ≤ x) (hy : y ≤ R) (hxy : x ≤ y) :
      f y ≤ f x ∧ f x - f y ≤ (a - d) * (y - x) := by
    have hlo : d ≤ 2 * α * Real.exp (2 * (p + x)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h2.le
    have hhi : 2 * α * Real.exp (2 * (p + y)) ≤ a :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h2.le
    have h₁ := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hxy)
    have h₂ := mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr hxy)
    unfold f residual
    constructor
    · linarith only [h₂,tangent_lower_bound hα p y x]
    · linarith only [h₁,tangent_lower_bound hα p x y]
  have ht : α * Real.exp t = β := by
    rw [Real.exp_log (div_pos hβ hα),mul_div_cancel₀ _ hα.ne']
  have hleft : f (-R) ≤ a * R := by
    have h : α * Real.exp (2 * (p + -R)) ≤ α * Real.exp t :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold R; linarith [neg_le_abs t])) hα.le
    unfold f residual
    linarith only [ht,h]
  have hright : -(a * R) ≤ f R := by
    have h : α * Real.exp t ≤ α * Real.exp (2 * (p + R)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold R; linarith [le_abs_self t])) hα.le
    unfold f residual
    linarith only [ht,h]
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  refine ⟨abs_le.mpr ⟨hright.trans (diff x R hx₁ le_rfl hx₂).1,
    (diff (-R) x le_rfl hx₂ hx₁).1.trans hleft⟩,?_⟩
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  change |f x - f y| ≤ _
  rcases le_total x y with h | h
  · obtain ⟨hf,hf'⟩ := diff x y hx₁ hy₂ h
    rw [abs_of_nonneg (sub_nonneg.mpr hf),abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf'
  · obtain ⟨hf,hf'⟩ := diff y x hy₁ hx₂ h
    rw [abs_sub_comm (f x) (f y),abs_of_nonneg (sub_nonneg.mpr hf),abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf'

variable [CompactSpace S]

set_option maxHeartbeats 800000 in
/-- The contraction estimate is needed only between successive iterates.
The limit belongs to the ambient space even if the chosen submodule is
not closed in the uniform norm. -/
private theorem shifted_iteration
    (A : Submodule ℝ C(S,ℝ)) (Solve : C(S,ℝ) → C(S,ℝ) → Prop)
    (sub : ∀ {u v f g}, Solve u f → Solve v g → Solve (u-v) (f-g))
    (a R k : ℝ) (ha : 0 < a) (hR : 0 ≤ R) (hk : 0 ≤ k) (hka : k < a)
    (estimate : ∀ u ∈ A, ∀ f ∈ A, Solve u (a • u + f) → ‖u‖ ≤ ‖f‖ / a)
    (shift : ∀ f ∈ A, ∃ u ∈ A, Solve u (a • u + f))
    (F : C(S,ℝ) → C(S,ℝ)) (hF : ∀ u ∈ A, F u ∈ A)
    (bound : ∀ u, ‖u‖ ≤ R → ‖F u‖ ≤ a * R)
    (lip : ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖F u - F v‖ ≤ k * ‖u - v‖) :
    ∃ (u : ℕ → C(S,ℝ)) (u₀ : C(S,ℝ)), (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 u₀) ∧
      ∀ n, Solve (u (n+1)) (a • u (n+1) + F (u n)) := by
  have hstep (x : A) : ∃ y : A, Solve y (a • (y : C(S,ℝ)) + F x) := by
    obtain ⟨y,hy,h⟩ := shift _ (hF _ x.property)
    exact ⟨⟨y,hy⟩,h⟩
  choose G hG using hstep
  let seq : ℕ → A := Nat.rec (0 : A) (fun _ x => G x)
  let u (n : ℕ) : C(S,ℝ) := (seq n).val
  have hu (n : ℕ) : u n ∈ A := (seq n).property
  have he (n : ℕ) : Solve (u (n+1)) (a • u (n+1) + F (u n)) := hG (seq n)
  have hb (n : ℕ) : ‖u n‖ ≤ R := by
    induction n with
    | zero => simpa only [show u 0 = 0 from rfl,norm_zero] using hR
    | succ n ih =>
      refine (estimate (u (n+1)) (hu (n+1)) (F (u n)) (hF _ (hu n)) (he n)).trans ?_
      rw [div_le_iff₀ ha,mul_comm R]
      exact bound _ ih
  let r := k / a
  have hr : 0 ≤ r := div_nonneg hk ha.le
  have hr' : r < 1 := (div_lt_one ha).mpr hka
  have hc (i j : ℕ) : ‖u (i+1) - u (j+1)‖ ≤ r * ‖u i - u j‖ := by
    have h := sub (he i) (he j)
    rw [add_sub_add_comm,← smul_sub] at h
    have hs := estimate _ (A.sub_mem (hu (i+1)) (hu (j+1))) _
      (A.sub_mem (hF _ (hu i)) (hF _ (hu j))) h
    refine hs.trans ((div_le_div_of_nonneg_right (lip _ _ (hb i) (hb j)) ha.le).trans ?_)
    unfold r
    exact le_of_eq (by ring)
  have hC : CauchySeq u := by
    refine SeminormedAddCommGroup.cauchySeq_of_le_geometric (C := ‖u 0 - u 1‖) hr' ?_
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine (hc n (n+1)).trans ((mul_le_mul_of_nonneg_left ih hr).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)
  obtain ⟨u₀,hl⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨u,u₀,hu,hl,he⟩

variable (A : Submodule ℝ C(S,ℝ)) (Solve : C(S,ℝ) → C(S,ℝ) → Prop)
    (one : (1 : C(S,ℝ)) ∈ A)
    (hexp : ∀ f ∈ A, expContinuous f ∈ A)
    (sub : ∀ {u v f g}, Solve u f → Solve v g → Solve (u-v) (f-g))
    (estimate : ∀ a : ℝ, 0 < a → ∀ u ∈ A, ∀ f ∈ A,
      Solve u (a • u + f) → ‖u‖ ≤ ‖f‖ / a)
    (shift : ∀ a : ℝ, 0 < a → ∀ f ∈ A, ∃ u ∈ A, Solve u (a • u + f))
    (v : C(S,ℝ)) (hv : v ∈ A)

include one hexp sub estimate shift hv

/-- Uniformly convergent iteration for any two positive constants. -/
theorem exponential_iteration_of_pos (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ (a : ℝ) (_ : 0 < a) (u : ℕ → C(S,ℝ)) (u₀ : C(S,ℝ)),
      (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 u₀) ∧
      ∀ n, Solve (u (n+1)) (a • (u (n+1) - u n) +
        α • expContinuous ((2 : ℝ) • (v + u n)) - β • (1 : C(S,ℝ))) := by
  obtain ⟨R,a,k,hR,ha,hk,hka,h⟩ := residual_bounds (norm_nonneg v) hα hβ
  let F := fun x : C(S,ℝ) =>
    α • expContinuous ((2 : ℝ) • (v + x)) - β • (1 : C(S,ℝ)) - a • x
  have hF (x : C(S,ℝ)) (hx : x ∈ A) : F x ∈ A :=
    A.sub_mem (A.sub_mem (A.smul_mem α (hexp _ (A.smul_mem _ (A.add_mem hv hx))))
      (A.smul_mem _ one)) (A.smul_mem _ hx)
  have he (x : C(S,ℝ)) (s : S) : F x s = residual α β a (v s) (x s) := by
    simp only [F,residual,ContinuousMap.sub_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,expContinuous_apply,smul_eq_mul,mul_one]
  have hp (x : C(S,ℝ)) (s : S) : |x s| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using x.norm_coe_le_norm s
  have hb (x : C(S,ℝ)) (hx : ‖x‖ ≤ R) : ‖F x‖ ≤ a * R := by
    apply ((F x).norm_le (mul_nonneg ha.le hR)).mpr
    intro s
    rw [Real.norm_eq_abs,he]
    exact (h _ (hp v s) _ ((hp x s).trans hx)).1
  have hl (x y : C(S,ℝ)) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖F x - F y‖ ≤ k * ‖x - y‖ := by
    apply ((F x - F y).norm_le (mul_nonneg hk (norm_nonneg _))).mpr
    intro s
    rw [Real.norm_eq_abs,ContinuousMap.sub_apply,he,he]
    exact ((h _ (hp v s) _ ((hp x s).trans hx)).2 _ ((hp y s).trans hy)).trans
      (mul_le_mul_of_nonneg_left (hp (x-y) s) hk)
  obtain ⟨u,u₀,hu,hc,hs⟩ := shifted_iteration A Solve sub a R k ha hR hk hka
    (estimate a ha) (shift a ha) F hF hb hl
  refine ⟨a,ha,u,u₀,hu,hc,?_⟩
  intro n
  convert hs n using 1
  unfold F
  rw [smul_sub]
  abel

/-- The scalar equation with coefficient two. -/
theorem exponential_iteration (β : ℝ) (hβ : 0 < β) :
    ∃ (a : ℝ) (_ : 0 < a) (u : ℕ → C(S,ℝ)) (u₀ : C(S,ℝ)),
      (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 u₀) ∧
      ∀ n, Solve (u (n+1)) (a • (u (n+1) - u n) +
        (2 : ℝ) • expContinuous ((2 : ℝ) • (v + u n)) - β • (1 : C(S,ℝ))) :=
  exponential_iteration_of_pos A Solve one hexp sub estimate shift v hv 2 β (by norm_num) hβ

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
