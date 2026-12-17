import ComplexFiberBundle.Geometry.Mabuchi.RoofReflection

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H f : E → ℝ} {x z h k : E} {r C K : ℝ}

namespace PlaneTest

theorem upper_pair (hr : 0 < r) (hf : Candidate A H x r f)
    (hC : 0 ≤ C) (hu : ∀ y ∈ ball x (3*r), ∀ v : E, ‖v‖ < r/4 →
      envelope A H x r (y+v) + envelope A H x r (y-v) - 2 * envelope A H x r y ≤ C*‖v‖^2)
    (hz : z ∈ ball x (3*r)) {v : E} (hh : ‖h‖ < r/16) (hv : ‖v‖ ≤ 3*‖h‖) :
    f (z+v) + f (z-v) ≤ 2*envelope A H x r z + 9*C*‖h‖^2 := by
  have hp : z+v ∈ ball x (4*r) := by
    rw [mem_ball,dist_eq_norm,add_sub_right_comm]
    rw [mem_ball,dist_eq_norm] at hz
    linarith [norm_add_le (z-x) v]
  have hm : z-v ∈ ball x (4*r) := by
    rw [mem_ball,dist_eq_norm,sub_right_comm]
    rw [mem_ball,dist_eq_norm] at hz
    linarith [norm_sub_le (z-x) v]
  have hb : C * ‖v‖ ^ 2 ≤ C * (3*‖h‖)^2 := by gcongr
  linarith only [hf.le_envelope hp,hf.le_envelope hm,hb,hu z hz v (by linarith)]

theorem lower_pair (hr : 0 < r) (hf : Candidate A H x r f)
    (hA : ∀ y ∈ closedBall x (7*r/2), ‖A y‖ ≤ K) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hu : ∀ y ∈ ball x (3*r), ∀ v : E, ‖v‖ < r/4 →
      envelope A H x r (y+v) + envelope A H x r (y-v) - 2 * envelope A H x r y ≤ C*‖v‖^2)
    (hz : z ∈ ball x (3*r)) (hh : ‖h‖ < r/16)
    (hp : z+h ∈ ball x (3*r)) (hm : z-h ∈ ball x (3*r)) :
    -(2*(10*C+10*K+1)*‖h‖^2) ≤
      envelope A H x r (z+h) + envelope A H x r (z-h) - 2*envelope A H x r z := by
  by_cases hn : h = 0
  · simp [hn]; linarith
  have hpos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  let B := (10*C+10*K+1)*‖h‖^2
  have hC' := mul_nonneg hC hpos.le
  have hK' := mul_nonneg hK hpos.le
  have hB : 4*K*‖h‖^2 ≤ B := by unfold B; linarith only [hC',hK',hpos]
  have hB' : 0 ≤ B := by positivity
  let U := envelope A H x r
  obtain ⟨w,hw,htop⟩ := exists_candidate_gt hf
    (show U z - ‖h‖^2/4 < U z by linarith only [hpos])
  by_contra! hlt
  let k := Complex.I • h
  have hkn : ‖k‖ = ‖h‖ := by simp [k,norm_smul]
  suffices 4*w z ≤ 4*U z - ‖h‖^2 by linarith only [this,htop]
  apply reflected_max hr hw hA hz hn hh (show k = Complex.I • h from rfl) hB
  intro s t hs ht hb
  have hs' : (2*B)*s^2 ≤ 2*B := by
    have hsq : s^2 ≤ 1 := by
      simpa using (pow_le_pow_left₀ (abs_nonneg s) hs 2)
    simpa using mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*B by positivity)
  rcases hb with u|v
  · have htv : ‖t • k‖ ≤ 3*‖h‖ := by
      rw [norm_smul,hkn,Real.norm_eq_abs]
      linarith only [norm_nonneg h,mul_le_mul_of_nonneg_right ht (norm_nonneg h)]
    have h1 := upper_pair hr hw hC hu hp hh htv
    have h2 := upper_pair hr hw hC hu hm hh htv
    have h3 : (-B)*t^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB') (sq_nonneg t)
    have h4 := add_le_add hs' h3
    have hall : (w (z+h+t • k) + w (z+h-t • k)) + (w (z-h+t • k) + w (z-h-t • k)) +
        (2*B)*s^2 + (-B)*t^2 ≤ 4*U z - ‖h‖^2 := by
      unfold U
      unfold B at h4
      have hj := add_le_add (add_le_add h1 h2) h4
      unfold B
      linarith only [hj,hlt,hC',hK',hpos]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp u with rfl|rfl
    · simpa only [reflected,line,one_smul,smul_neg,sub_eq_add_neg] using hall
    · simpa only [reflected,line,neg_smul,one_smul,neg_neg,smul_neg,sub_eq_add_neg,
        add_comm,add_left_comm,add_assoc] using hall
  · have h1 := upper_pair hr hw hC hu hz hh (plane_norm hkn hs ht)
    have h2 := upper_pair hr hw hC hu hz hh (plane_norm (h := h) (k := -k) (by simpa using hkn) hs ht)
    have h3 : (-B)*t^2 = -4*B := by rw [← sq_abs,v]; ring
    unfold reflected line U
    rw [h3]
    simp only [sub_eq_add_neg,neg_add,smul_neg,neg_neg,add_assoc] at h1 h2 ⊢
    have h4 := add_le_add (add_le_add h1 h2) hs'
    unfold B at h4 ⊢
    linarith only [h4,hC',hK',hpos]

end PlaneTest
end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
