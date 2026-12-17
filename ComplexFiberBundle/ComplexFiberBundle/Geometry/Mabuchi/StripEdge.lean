import ComplexFiberBundle.Geometry.Mabuchi.StripWeight

noncomputable section
open Real
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000

variable {M C S K L D p d e T U V F A B : ℝ}

/-- A positive maximum of the penalized comparison cannot occur at a chart
edge if the neighboring chart has the stated metric and weight bounds. -/
theorem strip_edge_impossible (hM : 1 ≤ M) (hC : 1 ≤ C) (hS : 0 ≤ S) (hK : 0 < K)
    (hL : 0 < L) (hD : 0 ≤ D) (hgap : C^2 * M^2 * exp 1 < exp D / 2)
    (hp : p = 1 ∨ p = 2) (hd : 0 < d) (he : 0 ≤ e) (hed : e ≤ M*d)
    (hT : 0 < T) (hKT : K*T*d^2 ≤ 1) (hLT : 2*C*T*exp (K*S) < L) (hd₁ : d ≤ 1)
    (hU : -S ≤ U) (hV : V-U ≤ T*d^2) (ha : L*exp D*d^p / C ≤ A)
    (hb : B ≤ C*L*e^p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : U + A*exp (K*U) < F)
    (hw : weightRoot K B F - V ≤ weightRoot K A F - U) : False := by
  let R := weightRoot K A F
  have hR : U < R := lt_of_not_ge fun h =>
    (not_le_of_gt hf) ((weightRoot_le_iff hK hA F U).mp h)
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hdp : 0 < d^p := Real.rpow_pos_of_pos hd _
  have hpow : d^2 ≤ d^p ∧ e^p ≤ M^2*d^p := by
    rcases hp with rfl|rfl
    · simp only [Real.rpow_one]
      exact ⟨by nlinarith,hed.trans
        (mul_le_mul_of_nonneg_right (by nlinarith : M ≤ M^2) hd.le)⟩
    · simp only [Real.rpow_two,le_refl,true_and,← mul_pow]
      exact pow_le_pow_left₀ he hed _
  have hbase := (div_le_iff₀ hC').mp ha
  have hsmall : B * exp 1 < A / 2 := by
    apply lt_of_mul_lt_mul_left _ hC'.le
    calc
      C * (B * exp 1) ≤ C * (C*L*(M^2*d^p) * exp 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hb.trans (mul_le_mul_of_nonneg_left hpow.2 (by positivity))) (exp_pos _).le) hC'.le
      _ = (C^2 * M^2 * exp 1) * (L*d^p) := by ring
      _ < (exp D / 2) * (L*d^p) := mul_lt_mul_of_pos_right hgap (mul_pos hL hdp)
      _ ≤ C * (A / 2) := by linarith only [hbase]
  have hB' : B * exp (K*(R+T*d^2)) ≤ A * exp (K*R) / 2 := by
    rw [mul_add,← mul_assoc K T,Real.exp_add]
    calc
      B * (exp (K*R) * exp (K*T*d^2)) =
          B * exp (K*T*d^2) * exp (K*R) := by ring
      _ ≤ A / 2 * exp (K*R) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKT) hB).trans hsmall.le) (exp_pos _).le
      _ = _ := by ring
  have hS' : 1 ≤ exp (K*S) := Real.one_le_exp (mul_nonneg hK.le hS)
  have hR' : 1 ≤ exp (K*R+K*S) :=
    Real.one_le_exp (by nlinarith only [mul_pos hK (show 0 < R+S by linarith)])
  have hstep : 2*T*d^2 < A * exp (K*R) := by
    apply lt_of_mul_lt_mul_right _ (mul_nonneg hC'.le (zero_le_one.trans hS'))
    calc
      2*T*d^2 * (C*exp (K*S)) = 2*C*T*exp (K*S)*d^2 := by ring
      _ ≤ 2*C*T*exp (K*S)*d^p := mul_le_mul_of_nonneg_left hpow.1
        (mul_nonneg (mul_nonneg (by positivity) hT.le) (exp_pos _).le)
      _ < L*d^p := mul_lt_mul_of_pos_right hLT hdp
      _ ≤ L*exp D*d^p := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hL.le (Real.one_le_exp hD)) hdp.le
      _ ≤ A*C := hbase
      _ ≤ A*C*exp (K*R+K*S) := le_mul_of_one_le_right (mul_nonneg hA hC'.le) hR'
      _ = A * exp (K*R) * (C*exp (K*S)) := by rw [Real.exp_add]; ring
  have htest : weightRoot K B F ≤ R + T*d^2 := by
    unfold R
    linarith only [hw,hV]
  have hcontra := (weightRoot_le_iff hK hB F (R+T*d^2)).mp htest
  have heq : R + A*exp (K*R) = F := weightRoot_eq hK hA F
  linarith only [hcontra,hstep,hB',heq]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
