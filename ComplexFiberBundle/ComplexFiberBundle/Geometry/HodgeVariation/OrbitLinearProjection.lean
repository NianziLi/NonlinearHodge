import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-! Complex-linear projection onto a slice in a real direct sum. -/

noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E H : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

local notation "ι" => Complex.I

/-- The complex-linear part of the second projection agrees with it
along the model map when the imaginary orbit directions project to zero. -/
theorem complex_projection_of_vertical
    (B : G × H →L[ℝ] E) (L : E →L[ℝ] G × H)
    (h : Function.LeftInverse L B) (hs : ∀ y : H, B (0,ι • y) = ι • B (0,y))
    (hg : ∀ x : G, (L (ι • B (x,0))).2 = 0) :
    ∃ p : E →L[ℂ] H, ∀ x, p (B x) = x.2 := by
  let T := (ContinuousLinearMap.snd ℝ G H).comp L
  let J : E →L[ℝ] E := ι • ContinuousLinearMap.id ℝ E
  let P : E →L[ℝ] H := (2:ℂ)⁻¹ • (T - ι • T.comp J)
  have hp (z : E) : P z = (2:ℂ)⁻¹ • (T z - ι • T (ι • z)) := rfl
  have hI (z : E) : P (ι • z) = ι • P z := by
    rw [hp,hp,smul_smul ι ι,Complex.I_mul_I,neg_one_smul,map_neg,smul_neg,sub_neg_eq_add,
      smul_comm ι ((2:ℂ)⁻¹),smul_sub,smul_smul ι ι,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,add_comm]
  let p : E →L[ℂ] H :=
    { toFun := P
      map_add' := map_add P
      map_smul' := by
        intro c v
        change P (c • v) = c • P v
        rw [← Complex.re_add_im c]
        simp only [add_smul,mul_smul,Complex.coe_smul,map_add,map_smul,hI]
      cont := P.continuous }
  refine ⟨p,?_⟩
  rintro ⟨x,y⟩
  have ht (q : G × H) : T (B q) = q.2 := congrArg Prod.snd (h q)
  have hb : T (ι • B (x,y)) = ι • y := by
    rw [show B (x,y) = B (x,0) + B (0,y) from by rw [← map_add]; simp,
      smul_add,← hs,map_add,ht,show T (ι • B (x,0)) = 0 from hg x,zero_add]
  change P (B (x,y)) = y
  rw [hp,hb,ht,smul_smul ι ι,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,
    ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

/-- An invariant orbit and a complex-linear slice suffice to extend
the second projection to a continuous complex-linear ambient map. -/
theorem complex_projection
    (B : G × H →L[ℝ] E) (L : E →L[ℝ] G × H)
    (h : Function.LeftInverse L B) (hs : ∀ y : H, B (0,ι • y) = ι • B (0,y))
    (hg : ∀ x : G, ∃ x' : G, B (x',0) = ι • B (x,0)) :
    ∃ p : E →L[ℂ] H, ∀ x, p (B x) = x.2 := by
  apply complex_projection_of_vertical B L h hs
  intro x
  obtain ⟨z,hz⟩ := hg x
  rw [← hz,h (z,0)]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
