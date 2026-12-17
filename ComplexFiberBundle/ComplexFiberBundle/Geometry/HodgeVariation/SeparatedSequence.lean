import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

/-- Lack of a uniform bound modulo a kernel gives unit representatives
uniformly separated from the kernel and tending to it in any bounded
family of homogeneous observations annihilating the kernel. -/
theorem separated_sequence {A : Type*} [AddCommGroup A] [Module ℂ A]
    (K : Submodule ℂ A) (N : A → ℝ)
    (hN : ∀ (c : ℂ) (a : A), N (c • a) = ‖c‖ * N a)
    (s : ℕ → A) (h : ¬ ∃ C : ℝ, ∀ n, ∃ k ∈ K, N (s n - k) ≤ C) :
    ∃ (u : ℕ → A) (φ : ℕ → ℕ) (c : ℕ → ℂ),
      Tendsto (fun n => ‖c n‖) atTop (𝓝 0) ∧
      (∀ n, N (u n) = 1) ∧ (∀ n, c n • s (φ n) - u n ∈ K) ∧
      ∀ n, ∀ k ∈ K, 1/2 ≤ N (u n - k) := by
  have far (C : ℝ) : ∃ n, ∀ k ∈ K, C < N (s n - k) := by
    by_contra! e
    exact h ⟨C,e⟩
  choose φ hφ using (fun n : ℕ => far (n+1))
  have near (n : ℕ) : ∃ k ∈ K, ∀ t ∈ K, N (s (φ n)-k) ≤ 2 * N (s (φ n)-t) := by
    let H := {v : ℝ | ∃ t ∈ K, v = N (s (φ n)-t)}
    have he : H.Nonempty := ⟨_,0,K.zero_mem,rfl⟩
    have hb : BddBelow H := by
      refine ⟨n+1,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact (hφ n t ht).le
    obtain ⟨v,⟨k,hk,rfl⟩,hv⟩ := exists_lt_of_csInf_lt he (lt_add_one (sInf H))
    refine ⟨k,hk,?_⟩
    intro t ht
    have hs : sInf H ≤ N (s (φ n)-t) := csInf_le hb ⟨t,ht,rfl⟩
    linarith [hφ n t ht,Nat.cast_nonneg (α := ℝ) n]
  choose k hk hnear using near
  let a (n : ℕ) := s (φ n) - k n
  let c (n : ℕ) := ((N (a n) : ℂ))⁻¹
  have hp (n : ℕ) : (n:ℝ)+1 < N (a n) := hφ n _ (hk n)
  have hpos (n : ℕ) : 0 < N (a n) := lt_trans (by positivity) (hp n)
  have hnorm (n : ℕ) : ‖c n‖ = (N (a n))⁻¹ := by
    rw [show c n = ((N (a n) : ℂ))⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hpos n)]
  have hc (n : ℕ) : c n ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact inv_ne_zero (hpos n).ne')
  refine ⟨fun n => c n • a n,φ,c,?_,?_,?_,?_⟩
  · simp only [hnorm]
    have ht : Tendsto (fun n => N (a n)) atTop atTop := by
      exact tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hp n).le)
        tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp ht
  · intro n
    rw [hN,hnorm,inv_mul_cancel₀ (hpos n).ne']
  · intro n
    dsimp only [a]
    rw [← smul_sub,sub_sub_cancel]
    exact K.smul_mem _ (hk n)
  · intro n t ht
    have hd : N (a n) ≤ 2 * N (a n - (c n)⁻¹ • t) := by
      dsimp only [a]
      rw [sub_sub]
      exact hnear n _ (K.add_mem (hk n) (K.smul_mem _ ht))
    rw [← smul_inv_smul₀ (hc n) t,← smul_sub,hN,hnorm,inv_mul_eq_div]
    exact (le_div_iff₀ (hpos n)).mpr (by linarith)

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
