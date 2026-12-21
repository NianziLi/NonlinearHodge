import NonlinearBKNMorphism.Analysis.ChernLu.KillingToledo
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Invariant metrics on irreducible factors

On a real irreducible invariant subspace two positive invariant
quadratic forms are proportional. Maximize their quotient on a norm
sphere. The entire extremal cone is linear by the parallelogram law
and invariant under the action.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open _root_.Metric
open scoped ContDiff

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def IrreducibleSubspace (A : K → E →L[ℝ] E) (S : Submodule ℝ E) : Prop :=
  (∀ k x, x ∈ S → A k x ∈ S) ∧
    ∀ T : Submodule ℝ E, T ≤ S → (∀ k x, x ∈ T → A k x ∈ T) → T ≠ ⊥ → T = S

omit [FiniteDimensional ℝ E] in
private theorem diagonal_smul (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) (r : ℝ) :
    B (r • x) (r • x) = r ^ 2 * B x x := by
  rw [map_smul B,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

theorem proportional_metrics (A : K → E →L[ℝ] E) (S : Submodule ℝ E)
    (hs : IrreducibleSubspace A S)
    (B H : E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ x ∈ S, x ≠ 0 → 0 < B x x) (hh : ∀ x ∈ S, x ≠ 0 → 0 < H x x)
    (ib : ∀ k x, B (A k x) (A k x) = B x x)
    (ih : ∀ k x, H (A k x) (A k x) = H x x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, H x x = r * B x x := by
  by_cases hS : S = ⊥
  · subst S
    exact ⟨1,one_pos,fun x hx => by simp [show x = 0 from hx]⟩
  let U := (S : Set E) ∩ sphere 0 1
  have hc : IsCompact U := (isCompact_sphere (0:E) 1).inter_left S.isClosed_of_finiteDimensional
  have hu (x : E) (hx : x ∈ S) (hne : x ≠ 0) : ‖x‖⁻¹ • x ∈ U := by
    have hn := norm_pos_iff.mpr hne
    refine ⟨S.smul_mem _ hx,?_⟩
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  have hz (x : E) (hx : x ∈ U) : x ≠ 0 := by
    intro he
    have h := hx.2
    simp [he] at h
  obtain ⟨u,hu₀,hnu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  let f := fun x => H x x / B x x
  have hf : ContinuousOn f U :=
    ((H.continuous.clm_apply continuous_id).continuousOn).div
      (B.continuous.clm_apply continuous_id).continuousOn
      (fun x hx => (hb x hx.1 (hz x hx)).ne')
  obtain ⟨v,hv,hm⟩ := hc.exists_isMaxOn ⟨_,hu u hu₀ hnu⟩ hf
  let r := f v
  have hv₀ := hb v hv.1 (hz v hv)
  have hr : 0 < r := div_pos (hh _ hv.1 (hz v hv)) hv₀
  let Q := r • B - H
  have hq (x : E) : Q x x = r * B x x - H x x := by simp [Q]
  have hn (x : E) (hx : x ∈ S) : 0 ≤ Q x x := by
    by_cases h : x = 0
    · simp [h]
    have h₁ := hu x hx h
    have h₂ := (div_le_iff₀ (hb _ h₁.1 (hz _ h₁))).mp (show f _ ≤ r from hm h₁)
    rw [diagonal_smul,diagonal_smul,mul_left_comm r] at h₂
    rw [hq,sub_nonneg]
    exact (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr h)))).mp h₂
  let T : Submodule ℝ E := {
    carrier := {x | x ∈ S ∧ Q x x = 0}
    zero_mem' := ⟨S.zero_mem,by simp⟩
    add_mem' := by
      intro x y hx hy
      refine ⟨S.add_mem hx.1 hy.1,le_antisymm ?_ (hn _ (S.add_mem hx.1 hy.1))⟩
      have h := hn _ (S.sub_mem hx.1 hy.1)
      rw [map_sub Q,sub_apply,map_sub,map_sub,hx.2,hy.2] at h
      rw [map_add Q,add_apply,map_add,map_add,hx.2,hy.2]
      linarith
    smul_mem' := by
      intro t x hx
      exact ⟨S.smul_mem t hx.1,by rw [diagonal_smul,hx.2,mul_zero]⟩ }
  have he : T = S := by
    apply hs.2 T (fun _ hx => hx.1)
    · intro k x hx
      refine ⟨hs.1 k x hx.1,?_⟩
      rw [hq,ib,ih,← hq]
      exact hx.2
    · intro hT
      have h₀ : v ∈ T := by
        refine ⟨hv.1,?_⟩
        rw [hq,show r = H v v / B v v from rfl,div_mul_cancel₀ _ hv₀.ne',sub_self]
      rw [hT] at h₀
      exact hz _ hv (show v = 0 from h₀)
  refine ⟨r,hr,?_⟩
  intro x hx
  have ht : x ∈ T := he.symm ▸ hx
  exact (sub_eq_zero.mp ((hq x).symm.trans ht.2)).symm

end NonlinearBKNMorphism.ChernLu.Normal
