import NonlinearBKNMorphism.Examples.Subfibrations.HiggsMetric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing

/-!
# Algebra of comparison of two harmonic metrics

For T = H⁻¹K, the two terms in the Laplacian of its trace are positive
weighted squares. Equality in the Higgs term implies that T commutes
with the Higgs field. At a nonzero nilpotent arrow this forces T to be
a scalar, since it is self-adjoint for H.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Comparison

open Matrix Complex
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

variable {H K P Q θ : M}

theorem posDef (hh : Hᴴ = H) (hp : Positive H) : H.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hh, fun x hx => ?_⟩
  have ha : (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
    have he : conj (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
      change star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x)
      rw [← star_dotProduct, star_mulVec, hh, dotProduct_mulVec]
    have e := congrArg Complex.im he
    rw [conj_im] at e
    linarith
  exact Complex.pos_iff.mpr ⟨by simpa [dotProduct, Fin.sum_univ_two, star_def] using hp x hx,ha.symm⟩

def rel (H K : M) := H⁻¹ * K

theorem mul_rel (hh : H.PosDef) (K : M) : H * rel H K = K := by
  let := hh.isUnit.invertible
  exact Matrix.mul_inv_cancel_left_of_invertible H K

theorem rel_change {Y Z g r : M} (hh : H.PosDef) (hy : Y.PosDef)
    (h₁ : Y = gᴴ * H * g) (h₂ : Z = gᴴ * K * g) (hg : g * r = 1) :
    (rel Y Z).trace = (rel H K).trace := by
  have h : Y * (rel Y Z * r) = Y * (r * rel H K) := by
    rw [← Matrix.mul_assoc, mul_rel hy, h₂, Matrix.mul_assoc, hg, Matrix.mul_one, h₁,
      ← Matrix.mul_assoc _ r, Matrix.mul_assoc _ g r, hg, Matrix.mul_one,
      Matrix.mul_assoc, mul_rel hh]
  have e := hy.isUnit.mul_right_inj.mp h
  calc
    _ = ((rel Y Z * r) * g).trace := by
      rw [Matrix.mul_assoc, mul_eq_one_comm.mp hg, Matrix.mul_one]
    _ = _ := by rw [e, trace_mul_cycle, hg, Matrix.one_mul]

def squared (H K C : M) := (H⁻¹ * Cᴴ * K * C).trace.re

theorem square_control (hh : H.PosDef) (hk : K.PosDef) (C : M) :
    0 ≤ squared H K C ∧ (squared H K C = 0 ↔ C = 0) := by
  obtain ⟨a,ha,ea⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hh.inv.isStrictlyPositive
  obtain ⟨b,hb,eb⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hk.isStrictlyPositive
  have e : (H⁻¹ * Cᴴ * K * C).trace = ((b * C * aᴴ)ᴴ * (b * C * aᴴ)).trace := by
    rw [ea, eb, star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm aᴴ]
    simp only [Matrix.mul_assoc]
  let X := b * C * aᴴ
  have hx := (posSemidef_conjTranspose_mul_self X).trace_nonneg
  unfold squared
  rw [e]
  have hn := Complex.nonneg_iff.mp hx
  refine ⟨hn.1, ?_⟩
  constructor
  · intro he
    have ht : (Xᴴ * X).trace = 0 := Complex.ext he hn.2.symm
    have h0 := trace_conjTranspose_mul_self_eq_zero_iff.mp ht
    exact hb.mul_right_inj.mp ((ha.star.mul_left_inj.mp (by
      simpa only [Matrix.mul_zero, Matrix.zero_mul, star_eq_conjTranspose] using h0)) :
      b * C = b * 0)
  · intro h
    simp [h]

theorem trace_pos (hh : H.PosDef) (hk : K.PosDef) : 0 < (rel H K).trace.re := by
  obtain ⟨h,hz⟩ := square_control hh hk 1
  have e := lt_of_le_of_ne h (Ne.symm (mt hz.mp one_ne_zero))
  simpa only [squared, rel, conjTranspose_one, Matrix.mul_one] using e

theorem adjoints (hh : H.PosDef) (hk : K.PosDef)
    (hp : H * P = θᴴ * H) (hq : K * Q = θᴴ * K) :
    H⁻¹ * (P - Q)ᴴ * K = θ * rel H K - rel H K * θ := by
  have hp' := congrArg Matrix.conjTranspose hp
  have hq' := congrArg Matrix.conjTranspose hq
  rw [conjTranspose_mul, conjTranspose_mul, hh.isHermitian.eq, conjTranspose_conjTranspose] at hp'
  rw [conjTranspose_mul, conjTranspose_mul, hk.isHermitian.eq, conjTranspose_conjTranspose] at hq'
  let := hh.isUnit.invertible
  rw [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ Qᴴ, hq',
    show H⁻¹ * Pᴴ * K = θ * rel H K by
      rw [← mul_rel hh K, ← Matrix.mul_assoc, Matrix.mul_assoc H⁻¹ Pᴴ H,
        hp', Matrix.inv_mul_cancel_left_of_invertible, mul_rel hh]]
  rw [rel, Matrix.mul_assoc]

theorem higgs_square (hh : H.PosDef) (hk : K.PosDef)
    (hp : H * P = θᴴ * H) (hq : K * Q = θᴴ * K) :
    (rel H K * ((θ * Q - Q * θ) - (θ * P - P * θ))).trace.re = squared H K (P-Q) := by
  rw [squared,adjoints hh hk hp hq]
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub]
  rw [Matrix.mul_assoc θ, Matrix.mul_assoc θ, trace_mul_comm θ, trace_mul_comm θ]
  simp only [Matrix.mul_assoc]
  ring_nf

theorem scalar_of_commute {p : ℂ} (hp : p ≠ 0) (hh : H.PosDef) (hk : K.PosDef)
    (ht : !![0,p;0,0] * rel H K = rel H K * !![0,p;0,0]) :
    K = ((rel H K).trace.re / 2 : ℝ) • H := by
  let T := rel H K
  have h0 : T 1 0 = 0 := by
    have h := congrFun (congrFun ht 0) 0
    have hx : p * T 1 0 = 0 := by simpa [Matrix.mul_apply,Fin.sum_univ_two,T] using h
    exact (mul_eq_zero.mp hx).resolve_left hp
  have h1 : T 1 1 = T 0 0 := by
    have h := congrFun (congrFun ht 0) 1
    apply mul_left_cancel₀ hp
    simpa [Matrix.mul_apply,Fin.sum_univ_two,T,mul_comm] using h
  have e : Tᴴ * H = H * T := by
    have h : H * T = K := mul_rel hh K
    exact (show Tᴴ * H = K by
      simpa only [conjTranspose_mul, hh.isHermitian.eq, hk.isHermitian.eq] using
        congrArg Matrix.conjTranspose h).trans h.symm
  have hn := (Complex.pos_iff.mp (show 0 < H 0 0 from hh.diag_pos)).1
  have hn' : H 0 0 ≠ 0 := by intro h; simp [h] at hn
  have h2 : conj (T 0 0) = T 0 0 := by
    apply mul_right_cancel₀ hn'
    have h := congrFun (congrFun e 0) 0
    simpa [Matrix.mul_apply,Fin.sum_univ_two,h0,star_def,mul_comm] using h
  have h3 : T 0 1 = 0 := by
    have h := congrFun (congrFun e 0) 1
    simp [Matrix.mul_apply,Fin.sum_univ_two,h0,h1,h2] at h
    rw [mul_comm (T 0 0)] at h
    have hx : H 0 0 * T 0 1 = 0 := add_right_cancel
      (show H 0 0 * T 0 1 + H 0 1 * T 0 0 = 0 + H 0 1 * T 0 0 by
        rw [zero_add]; exact h.symm)
    exact (mul_eq_zero.mp hx).resolve_left hn'
  have hm : ((T.trace.re / 2 : ℝ) : ℂ) = T 0 0 := by
    have hi := congrArg Complex.im h2
    rw [conj_im] at hi
    apply Complex.ext <;> simp [Matrix.trace,Fin.sum_univ_two,h1]
    linarith
  have hs : T = (T.trace.re / 2 : ℝ) • (1 : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0,h1,h3,Complex.real_smul,hm]
  calc
    _ = H * T := (mul_rel hh K).symm
    _ = _ := by rw [hs, Matrix.mul_smul, Matrix.mul_one]

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Comparison
