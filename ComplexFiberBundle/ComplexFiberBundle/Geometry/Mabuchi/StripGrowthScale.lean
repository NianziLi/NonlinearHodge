import ComplexFiberBundle.Geometry.Mabuchi.StripWeight

noncomputable section
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000

/-- One large coefficient works for first and second differences. A
positive weighted excess then forces its displacement into the common
small range, while keeping the exponential penalty bounded. -/
theorem growth_scale_pos {C S K T W ε : ℝ} (hC' : 0 < C) (hS : 0 < S) (hK : 0 < K)
    (hT : 0 < T) (hW : 0 < W) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ 2*C*T*Real.exp (K*S) < L ∧
      ∀ p : ℝ, (p=1 ∨ p=2) → ∀ d F U A : ℝ, 0 < d → F ≤ S → -S ≤ U →
        L*d^p/C ≤ A → U + A*Real.exp (K*U) < F →
        let P := A*Real.exp (K*weightRoot K A F)
        W*d^p < P ∧ P ≤ 2*S ∧ d < ε ∧ d ≤ 1 ∧ K*T*d^2 ≤ 1 := by
  let δ := min ε (min 1 (K*T)⁻¹)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδe : δ ≤ ε := min_le_left _ _
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ (K*T)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  let D := W + 2*S / δ^2
  have hsd := div_pos (mul_pos (by norm_num : (0:ℝ) < 2) hS) (sq_pos_of_pos hδ)
  have hD : 0 < D := add_pos hW hsd
  let B := Real.exp (K*(-S))
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨L,hL,hL'⟩ := exists_gt (max (2*C*T*Real.exp (K*S)) (D*C/B)) |>.imp
    (fun _ h => max_lt_iff.mp h)
  have hL₀ : 0 < L := lt_trans (by positivity) hL
  refine ⟨L,hL₀,hL,?_⟩
  intro p hp d F U A hd hF hU hA hf
  have hdp : 0 < d^p := Real.rpow_pos_of_pos hd p
  have hA₀ : 0 < A := lt_of_lt_of_le (by positivity) hA
  let R := weightRoot K A F
  have hr : U < R := lt_of_not_ge (fun h => hf.not_ge ((weightRoot_le_iff hK hA₀.le F U).mp h))
  let P := A * Real.exp (K*R)
  have hP : P ≤ 2*S := by
    have eq : R + P = F := weightRoot_eq hK hA₀.le F
    linarith only [eq,hF,hU,hr]
  have hmin : D*d^p < P := by
    calc
      _ < L*d^p/C * B := by
        rw [div_mul_eq_mul_div,lt_div_iff₀ hC']
        linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hB).mp hL') hdp]
      _ ≤ A * B := mul_le_mul_of_nonneg_right hA hB.le
      _ ≤ P := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hU.trans hr.le) hK.le)) hA₀.le
  have hsmall : d < δ := by
    by_contra! hd'
    have hp' : δ^2 ≤ d^p := by
      rcases hp with rfl|rfl
      · rw [Real.rpow_one,sq]
        exact (mul_le_of_le_one_right hδ.le hδ₁).trans hd'
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ hδ.le hd' 2
    have hq : 2*S ≤ D*δ^2 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp (le_add_of_nonneg_left hW.le)
    exact hmin.not_ge (hP.trans (hq.trans (mul_le_mul_of_nonneg_left hp' hD.le)))
  have h₁ := hsmall.le.trans hδ₁
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsd.le) hdp.le) hmin,
    hP,hsmall.trans_le hδe,h₁,?_⟩
  have hkt := mul_pos hK hT
  calc
    K*T*d^2 ≤ K*T*d := mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hd.le h₁) hkt.le
    _ ≤ K*T*(K*T)⁻¹ := mul_le_mul_of_nonneg_left (hsmall.le.trans hδ₂) hkt.le
    _ = 1 := mul_inv_cancel₀ hkt.ne'

/-- Version for a metric threshold normalized to be at least one. -/
theorem growth_scale {C S K T W ε : ℝ} (hC : 1 ≤ C) (hS : 0 < S) (hK : 0 < K)
    (hT : 0 < T) (hW : 0 < W) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ 2*C*T*Real.exp (K*S) < L ∧
      ∀ p : ℝ, (p=1 ∨ p=2) → ∀ d F U A : ℝ, 0 < d → F ≤ S → -S ≤ U →
        L*d^p/C ≤ A → U + A*Real.exp (K*U) < F →
        let P := A*Real.exp (K*weightRoot K A F)
        W*d^p < P ∧ P ≤ 2*S ∧ d < ε ∧ d ≤ 1 ∧ K*T*d^2 ≤ 1 :=
  growth_scale_pos (zero_lt_one.trans_le hC) hS hK hT hW he

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
