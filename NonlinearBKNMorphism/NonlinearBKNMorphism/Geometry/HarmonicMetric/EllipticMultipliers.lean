import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith

/-!
# Holomorphic multipliers on a square elliptic curve

An entire function with unitary multipliers is constant, and is zero if
one of the multipliers is nontrivial. The bound is obtained by reducing
its norm to a compact fundamental square.
-/

noncomputable section
open Set Complex

namespace NonlinearBKNMorphism.Polarized.Jumping.Lattice

theorem bounded {f : ℂ → ℂ} (hf : Continuous f)
    (h₁ : Function.Periodic (fun z => ‖f z‖) 1)
    (h₂ : Function.Periodic (fun z => ‖f z‖) I) :
    Bornology.IsBounded (range f) := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) 2).image hf).isBounded.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  use C
  rintro _ ⟨z,rfl⟩
  let w := z - ⌊z.re⌋ • (1:ℂ) - ⌊z.im⌋ • I
  have hw : w ∈ Metric.closedBall (0:ℂ) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hr : w.re = Int.fract z.re := by simp [w,zsmul_eq_mul]
    have hi : w.im = Int.fract z.im := by simp [w,zsmul_eq_mul]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [hr,hi,abs_of_nonneg (Int.fract_nonneg _),abs_of_nonneg (Int.fract_nonneg _)]
    linarith [Int.fract_lt_one z.re,Int.fract_lt_one z.im]
  have he : ‖f w‖ = ‖f z‖ :=
    ((h₂.zsmul ⌊z.im⌋).sub_eq _).trans ((h₁.zsmul ⌊z.re⌋).sub_eq z)
  rw [← he]
  exact hC (f w) ⟨w,hw,rfl⟩

theorem constant {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {m n : ℂ} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1)
    (h₁ : ∀ z, f (z + 1) = m * f z) (h₂ : ∀ z, f (z + I) = n * f z)
    (w z : ℂ) : f w = f z := by
  apply hf.apply_eq_apply_of_bounded
  exact bounded hf.continuous (fun x => by simp only [h₁ x,norm_mul,hm,one_mul])
    (fun x => by simp only [h₂ x,norm_mul,hn,one_mul])

theorem vanishes {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {m : ℂ} (hm : ‖m‖ = 1) (hne : m ≠ 1)
    (h₁ : ∀ z, f (z + 1) = m * f z) (h₂ : ∀ z, f (z + I) = f z)
    (z : ℂ) : f z = 0 := by
  have hc := constant hf hm (norm_one (α := ℂ)) h₁ (by simpa only [one_mul] using h₂) (z+1) z
  rw [h₁] at hc
  exact (mul_eq_zero.mp (show (m - 1) * f z = 0 from by rw [sub_mul,one_mul,hc,sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

end NonlinearBKNMorphism.Polarized.Jumping.Lattice

