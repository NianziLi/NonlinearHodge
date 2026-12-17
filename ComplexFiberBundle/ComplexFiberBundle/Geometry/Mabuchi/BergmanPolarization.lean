import ComplexFiberBundle.Geometry.Mabuchi.BergmanEstimate
import ComplexFiberBundle.Geometry.Mabuchi.BergmanPlaneJet
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ}

namespace Levi
abbrev E (n : ℕ) := ℂ × Coord n
abbrev Hess (n : ℕ) := E n →L[ℝ] E n →L[ℝ] ℝ

/-- Polarization of the average of the two real second derivatives. -/
def B (H : Hess n) (v w : E n) : ℂ :=
  ((H v w : ℂ) + (H (Complex.I • v) (Complex.I • w) : ℂ) +
    Complex.I * ((H v (Complex.I • w) : ℂ) - (H (Complex.I • v) w : ℂ))) / 4

variable {H : Hess n}

theorem swap (hs : ∀ v w, H v w = H w v) (v w : E n) :
    B H w v = conj (B H v w) := by
  unfold B
  rw [hs w v, hs (Complex.I • w) (Complex.I • v), hs w (Complex.I • v),
    hs (Complex.I • w) v]
  simp only [map_div₀, map_add, map_mul, map_sub, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

theorem addL (H : Hess n) (v w p : E n) : B H (v + w) p = B H v p + B H w p := by
  simp only [B, smul_add, map_add, add_apply, Complex.ofReal_add]
  ring

theorem smulL (H : Hess n) (a : ℂ) (v p : E n) :
    B H (a • v) p = a * B H v p := by
  have hsplit : a • v = a.re • v + a.im • (Complex.I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul a.im, smul_smul, ← add_smul,
      Complex.re_add_im]
  have hreal (r : ℝ) (q : E n) : B H (r • q) p = (r : ℂ) * B H q p := by
    rw [B, smul_comm Complex.I r]
    simp only [B, map_smul, smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have himag : B H (Complex.I • v) p = Complex.I * B H v p := by
    unfold B
    rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    simp only [map_neg, neg_apply, Complex.ofReal_neg, ← mul_div_assoc, mul_add,
      ← mul_assoc, Complex.I_mul_I]
    ring
  rw [hsplit, addL, hreal, hreal, himag, ← mul_assoc, ← add_mul, Complex.re_add_im]

theorem addR (hs : ∀ v w, H v w = H w v) (p v w : E n) :
    B H p (v + w) = B H p v + B H p w := by
  rw [swap hs (v+w) p, addL, map_add, ← swap hs, ← swap hs]

theorem smulR (hs : ∀ v w, H v w = H w v) (a : ℂ) (p v : E n) :
    B H p (a • v) = conj a * B H p v := by
  rw [swap hs (a • v) p, smulL, map_mul, ← swap hs]

theorem sumL (H : Hess n) (u : Fin n → E n) (w : E n) :
    B H (∑ i, u i) w = ∑ i, B H (u i) w := by
  let L : E n →ₗ[ℂ] ℂ := {
    toFun := fun v => B H v w
    map_add' := fun x y => addL H x y w
    map_smul' := fun a x => smulL H a x w }
  exact map_sum L u _

theorem sumR (hs : ∀ v w, H v w = H w v) (u : Fin n → E n) (p : E n) :
    B H p (∑ i, u i) = ∑ i, B H p (u i) := by
  rw [swap hs _ p, sumL, map_sum]
  exact Finset.sum_congr rfl fun i _ => (swap hs _ _).symm

def time (n : ℕ) : E n := (1,0)
def space (j : Fin n) : E n := (0, axis j)

theorem split (a : ℂ) (y : Coord n) :
    ((a,y) : E n) = a • time n + ∑ j, y j • space j := by
  ext i <;> simp [time, space, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, axis_apply,
    mul_ite]

theorem expansion (hs : ∀ v w, H v w = H w v) (a : ℂ) (y : Coord n) :
    (B H (a,y) (a,y)).re =
      (B H (time n) (time n)).re * ‖a‖ ^ 2 +
      2 * (∑ l, B H (time n) (space l) * a * conj (y l)).re +
      (∑ j, ∑ l, B H (space j) (space l) * y j * conj (y l)).re := by
  let A := a • time n
  let Y := ∑ j, y j • space j
  have hA : B H A A = ((‖a‖ ^ 2 : ℝ) : ℂ) * B H (time n) (time n) := by
    unfold A
    rw [smulL, smulR hs, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hC : B H A Y = ∑ l, B H (time n) (space l) * a * conj (y l) := by
    unfold A Y
    rw [sumR hs]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smulL, smulR hs]
    ring
  have hY : B H Y Y = ∑ j, ∑ l, B H (space j) (space l) * y j * conj (y l) := by
    unfold Y
    rw [sumL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sumR hs]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smulL, smulR hs]
    ring
  rw [split a y, ← hC, ← hY]
  change (B H (A + Y) (A + Y)).re = _
  rw [addL, addR hs, addR hs, hA, swap hs A Y]
  simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring


end Levi

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
