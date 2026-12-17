import ComplexFiberBundle.Geometry.WeilCriterion.WeilAtiyah
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # The trace correction for the kernel filtration

If the corrected transition derivative preserves the kernels of the
powers of a nilpotent endomorphism, its product with that endomorphism
strictly lowers the filtration. Its trace therefore vanishes.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private theorem trace_mul_of_preserves_kernels (N P : V →L[ℂ] V) (nil : IsNilpotent N)
    (pres : ∀ n ≤ Module.finrank ℂ V, ∀ x, (N ^ n) x = 0 → (N ^ n) (P x) = 0) :
    LinearMap.trace ℂ V (N.comp P).toLinearMap = 0 := by
  have hN : IsNilpotent N.toLinearMap := nil.map ContinuousLinearMap.toLinearMapRingHom
  have top : N.toLinearMap ^ Module.finrank ℂ V = 0 := by
    simpa only [hN.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] using
      N.toLinearMap.aeval_self_charpoly
  have kills (n : ℕ) (hn : n ≤ Module.finrank ℂ V) :
      ∀ x, (N ^ n) x = 0 → ((N.comp P).toLinearMap ^ n) x = 0 := by
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero] at hx ⊢
      exact hx
    | succ n ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply]
      apply ih (Nat.le_of_succ_le hn)
      have h := pres (n + 1) hn x hx
      rw [pow_succ, ContinuousLinearMap.mul_apply] at h
      exact h
  apply isNilpotent_iff_eq_zero.mp
  apply LinearMap.isNilpotent_trace_of_isNilpotent
  refine ⟨Module.finrank ℂ V, LinearMap.ext fun x => kills _ le_rfl x ?_⟩
  change (ContinuousLinearMap.toLinearMapRingHom (N ^ Module.finrank ℂ V)) x = 0
  rw [map_pow]
  exact LinearMap.congr_fun top x

/-- The transition trace equals the difference of the local correction traces,
with the source endomorphism obtained by conjugating the target one. -/
theorem trace_power_correction (N T U D C E : V →L[ℂ] V)
    (inv : ∀ x, T (U x) = x) (inv' : ∀ x, U (T x) = x) (nil : IsNilpotent N)
    (flag : ∀ n ≤ Module.finrank ℂ V, ∀ x, (N ^ n) (T x) = 0 →
      (N ^ n) (D x + T (C x) - E (T x)) = 0) :
    LinearMap.trace ℂ V (N.comp (D.comp U)).toLinearMap =
      LinearMap.trace ℂ V (N.comp E).toLinearMap -
        LinearMap.trace ℂ V ((U.comp (N.comp T)).comp C).toLinearMap := by
  let P := (D + T.comp C - E.comp T).comp U
  have pres (n : ℕ) (hn : n ≤ Module.finrank ℂ V) (x : V) (hx : (N ^ n) x = 0) :
      (N ^ n) (P x) = 0 := by
    obtain ⟨y, rfl⟩ : ∃ y, T y = x := ⟨U x, inv x⟩
    change (N ^ n) ((D + T.comp C - E.comp T) (U (T y))) = 0
    rw [inv']
    exact flag n hn y hx
  have decomp : (N.comp P).toLinearMap =
      (N.comp (D.comp U)).toLinearMap +
      ((N.comp (T.comp C)).toLinearMap.comp U.toLinearMap) - (N.comp E).toLinearMap := by
    apply LinearMap.ext
    intro x
    change N (D (U x) + T (C (U x)) - E (T (U x))) = N (D (U x)) + N (T (C (U x))) - N (E x)
    rw [inv, map_sub, map_add]
  have van := trace_mul_of_preserves_kernels N P nil pres
  rw [decomp, map_sub, map_add, LinearMap.trace_comp_comm' U.toLinearMap] at van
  exact eq_sub_of_add_eq (sub_eq_zero.mp van)

end NonlinearHodge.PaperGeometry.Weil.Remak
