import ComplexFiberBundle.Geometry.Mabuchi.StripContract

noncomputable section
open Set Filter
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


private theorem strip_error_size {M R H T W S : ℝ}
    (hM : 1 ≤ M) (hR : 1 ≤ R) (hH : 0 ≤ H) (h₁ : H ≤ 1)
    (hW : 0 ≤ W) (hT : W ≤ T) (hS : T^2 ≤ 3*S) :
    let d := R*T*H
    4*M^2 * (W*d + d^2) + M*H * (M*W + d)^2 ≤ 36*M^3*R^2*H*S := by
  let d := R*T*H
  have hm := zero_lt_one.trans_le hM
  have hr := zero_lt_one.trans_le hR
  have ht := hW.trans hT
  have hd : 0 ≤ d := by unfold d; positivity
  have hw : W ≤ R*T := hT.trans (le_mul_of_one_le_left ht hR)
  have hd' : d ≤ R*T := mul_le_of_le_one_right (by positivity) h₁
  have hwd : W*d + d^2 ≤ 2*R^2*T^2*H := calc
    W*d + d^2 = (W + d)*d := by ring
    _ ≤ (R*T + R*T)*d := mul_le_mul_of_nonneg_right (add_le_add hw hd') hd
    _ = _ := by unfold d; ring
  have hmw : M*W + d ≤ 2*M*(R*T) := by
    have h₁' : M*W ≤ M*(R*T) := mul_le_mul_of_nonneg_left hw hm.le
    have h₂' : d ≤ M*(R*T) := hd'.trans (le_mul_of_one_le_left (by positivity) hM)
    linarith only [h₁',h₂']
  have hm' : M^2 ≤ M^3 := by
    rw [show M^3 = M^2*M by ring]
    exact le_mul_of_one_le_right (sq_nonneg _) hM
  calc
    4*M^2 * (W*d + d^2) + M*H * (M*W + d)^2 ≤
        4*M^3 * (2*R^2*T^2*H) + M*H * (2*M*(R*T))^2 := by
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num)) hwd (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmw 2) (by positivity))
    _ = 12*M^3*R^2*H*T^2 := by ring
    _ ≤ 12*M^3*R^2*H*(3*S) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

private theorem strip_absorb {M K P R H S W Q : ℝ}
    (hM : 1 ≤ M) (hK : 10*M^2 ≤ K) (hp : 0 < P)
    (hP : (100*M^3*R^2)*H ≤ P) (hH : 0 ≤ H) (hS : 0 < S)
    (hQ : M⁻¹ * W^2 ≤ Q) :
    2 * (Q + 36*M^3*R^2*H*S) + P * (M*W^2 - 2*(S-W^2)) < 2 * (1+K*P) * Q := by
  have hm := zero_lt_one.trans_le hM
  have hQ' := (inv_mul_le_iff₀ hm).mp hQ
  have hq : 0 ≤ Q := le_trans (by positivity) hQ
  have hk : M * W^2 ≤ K*Q / 10 := by
    linarith only [mul_le_mul_of_nonneg_left hQ' hm.le,
      mul_le_mul_of_nonneg_right hK hq]
  have hk' : (M+2)*W^2 ≤ 2*K*Q := by
    have hw : W^2 ≤ M*W^2 := le_mul_of_one_le_left (sq_nonneg _) hM
    linarith only [hk,hw,mul_nonneg hm.le (sq_nonneg W)]
  have he : 2 * (36*M^3*R^2*H*S) ≤ P*S := by
    linarith only [mul_le_mul_of_nonneg_right hP hS.le,
      show 0 ≤ M^3 * R^2 * H * S by positivity]
  linarith only [he,mul_le_mul_of_nonneg_left hk' hp.le,mul_pos hp hS]

theorem strip_first_bound {A : Coord n → Bilinear n} {z h : Coord n} {K M R P : ℝ}
    (hM : 1 ≤ M) (hK : 10*M^2 ≤ K) (hR : 1 ≤ R) (hp : 0 < P)
    (hP : (100*M^3*R^2)*‖h‖ ≤ P) (hh : ‖h‖ ≤ 1)
    (ha : RoofSemi (A z)) (hA : ‖A z‖ ≤ M)
    (hl : ∀ w, M⁻¹*‖w‖^2 ≤ A z w (Complex.I • w))
    (hu : ∀ w, A z w (Complex.I • w) ≤ M*‖w‖^2)
    (hv : ∀ w, A (z+h) w (Complex.I • w) ≤
      A z w (Complex.I • w) + M*‖h‖*‖w‖^2)
    {r s : ℝ} {w : Coord n} {ℓ : ℂ}
    (hne : r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0)
    (he : ‖ℓ + ((K*P/(1+K*P) : ℝ) : ℂ) * stripProj (A z) h w‖ ≤
      R * (|r| + |s| + ‖w‖)) :
    2*A (z+h) (w + ℓ • h) (Complex.I • (w + ℓ • h)) +
      P * (M*‖w‖^2 - 2*(r^2+s^2)) <
      2*(1+K*P)*A z w (Complex.I • w) := by
  let T := |r| + |s| + ‖w‖
  let S := r^2+s^2+‖w‖^2
  let t := K*P/(1+K*P)
  let e := (ℓ + (t : ℂ) * stripProj (A z) h w) • h
  let d := R*T*‖h‖
  let b := w + ℓ • h
  have hT : ‖w‖ ≤ T := le_add_of_nonneg_left (by positivity)
  have hS : 0 < S := by
    unfold S
    rcases hne with hr|hs|hw
    · positivity
    · positivity
    · have := norm_pos_iff.mpr hw
      positivity
  have hTS : T^2 ≤ 3*S := by
    unfold T S
    nlinarith only [sq_abs r,sq_abs s,sq_nonneg (|r| - |s|),
      sq_nonneg (|r| - ‖w‖),sq_nonneg (|s| - ‖w‖)]
  have hk : 0 ≤ K := (by positivity : 0 ≤ 10*M^2).trans hK
  have ht : t ∈ Icc (0:ℝ) 1 := by
    unfold t
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hed : ‖e‖ ≤ d := by
    unfold e
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg h)
  have heq : w - ((t : ℂ) * stripProj (A z) h w) • h + e = b := by
    unfold e b
    rw [add_smul]
    abel
  have ht' := strip_projection_error ha h w ht e hM hl hu hA hed
  dsimp only at ht'
  rw [heq] at ht'
  have hb : A (z+h) b (Complex.I • b) ≤ A z w (Complex.I • w) + 36*M^3*R^2*‖h‖*S := by
    have hsize : 4*M^2 * (‖w‖*d + d^2) + M*‖h‖ * (M*‖w‖ + d)^2 ≤ 36*M^3*R^2*‖h‖*S :=
      strip_error_size hM hR (norm_nonneg h) hh (norm_nonneg w) hT hTS
    have hnorm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg b) ht'.2 2) (mul_nonneg (zero_le_one.trans hM) (norm_nonneg h))
    linarith only [hv b,ht'.1,hnorm,hsize]
  have htgt := strip_absorb hM hK hp hP (norm_nonneg h) hS (hl w)
  dsimp only [S,b] at hb htgt
  linarith only [hb,htgt]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
