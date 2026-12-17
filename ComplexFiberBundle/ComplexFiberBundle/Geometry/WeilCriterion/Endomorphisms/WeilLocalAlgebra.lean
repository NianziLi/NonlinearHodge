import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Algebra.Bilinear

/-! # Endomorphisms of an indecomposable object

Fitting decomposition in the left regular representation produces an
idempotent in the original algebra. No commutativity is required.
-/

namespace NonlinearHodge.PaperGeometry.Weil

variable {R : Type*} [Ring R] [Algebra ℂ R] [FiniteDimensional ℂ R]

/-- An element of a finite-dimensional complex algebra with no nontrivial
idempotents is a scalar plus a nilpotent. This applies to the algebra of
global holomorphic endomorphisms of an indecomposable bundle. -/
theorem scalar_plus_nilpotent
    (indecomposable : ∀ e : R, e * e = e → e = 0 ∨ e = 1) (a : R) :
    ∃ c : ℂ, IsNilpotent (a - algebraMap ℂ R c) := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact ⟨0, 1, h.elim _ _⟩
  | inr h =>
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (LinearMap.mulLeft ℂ a)
    obtain ⟨w,hw⟩ := hc.exists_hasEigenvector
    let b := a - algebraMap ℂ R c
    have killed : b * w = 0 := by
      unfold b
      rw [sub_mul, ← Algebra.smul_def]
      exact sub_eq_zero.mpr hw.apply_eq_smul
    obtain ⟨n,hs,hn⟩ := ((LinearMap.mulLeft ℂ b).eventually_isCompl_ker_pow_range_pow.and
      (Filter.eventually_gt_atTop 0)).exists
    rw [LinearMap.pow_mulLeft] at hs
    let f := LinearMap.mulLeft ℂ (b ^ n)
    have htop : (1 : R) ∈ LinearMap.ker f ⊔ LinearMap.range f :=
      hs.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨k,hk,e,he,hke⟩ := Submodule.mem_sup.mp htop
    have right (x : R) : e * x ∈ LinearMap.range f := by
      obtain ⟨y,hy⟩ := he
      exact ⟨y * x, by rw [← hy]; exact (mul_assoc _ _ _).symm⟩
    have hproj : e * e = e := by
      have hk' : k * e ∈ LinearMap.ker f := by
        change b ^ n * k = 0 at hk
        change b ^ n * (k * e) = 0
        rw [← mul_assoc, hk, zero_mul]
      have eq : k * e + e * e = e := by rw [← add_mul, hke, one_mul]
      have hr : k * e ∈ LinearMap.range f := by
        rw [show k * e = e - e * e from eq_sub_of_add_eq eq]
        exact (LinearMap.range f).sub_mem he (right e)
      rw [Submodule.disjoint_def.mp hs.disjoint _ hk' hr, zero_add] at eq
      exact eq
    rcases indecomposable e hproj with hzero | hone
    · rw [hzero,add_zero] at hke
      change b ^ n * k = 0 at hk
      rw [hke,mul_one] at hk
      exact ⟨c,n,hk⟩
    · have hwk : w ∈ LinearMap.ker f := by
        change b ^ n * w = 0
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rw [pow_succ, mul_assoc, killed, mul_zero]
      have hwr := right w
      rw [hone, one_mul] at hwr
      exact (hw.2 (Submodule.disjoint_def.mp hs.disjoint _ hwk hwr)).elim

end NonlinearHodge.PaperGeometry.Weil
