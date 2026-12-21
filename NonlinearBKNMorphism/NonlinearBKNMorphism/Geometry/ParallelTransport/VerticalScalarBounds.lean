import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalScalarSpeed
noncomputable section
open Filter
open scoped Topology
namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
set_option maxHeartbeats 2400000

namespace Scale

variable {C P : ℕ → ℝ} {D h : ℝ} {m i : ℕ}

theorem smooth_cost (hh : 0 < h) (h1 : h ≤ 1) (D : ℝ) :
    smoothingCost h D 16 * h ≤ cost D := by
  unfold smoothingCost cost
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hh.ne']
  exact add_le_add_left (mul_le_of_le_one_right (by positivity) h1) _

theorem lowBound {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hh : 0 < h) (h1 : h ≤ 1)
    (hu : h * A ≤ 1) (hv : h * B ≤ 1) (hx : h * (48 * (3 * (m:ℝ) + 4)) ≤ 1)
    (hD : 0 ≤ D)
    (hA : A = rate C (innerRadius i) (outerRadius i) m 1 * cost D)
    (hB : B = rate C (innerRadius i) (outerRadius i) m 2 * cost D) :
    stepD C m D i h (h^6) ≤ h^4 ∧
    48 * (stepP C m D i h (h^6) (1/h^4) + 4 * stepD C m D i h (h^6) * h^6) ≤
    (h * Real.sqrt h)^6 := by
  have hc : 0 < cost D := by unfold cost; positivity
  have bound (R : ℝ) (hr : 0 ≤ R * cost D) (hv : h * (R * cost D) ≤ 1) :
      R * smoothingCost h D 16 * h^2 ≤ 1 := by
    have hR : 0 ≤ R := nonneg_of_mul_nonneg_left hr hc
    calc
      _ = h * (R * (smoothingCost h D 16 * h)) := by ring
      _ ≤ h * (R * cost D) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (smooth_cost hh h1 D) hR) hh.le
      _ ≤ _ := hv
  subst A B
  have hd : stepD C m D i h (h^6) ≤ h^4 := by
    unfold stepD
    convert mul_le_mul_of_nonneg_right (bound _ hb hv) (show 0 ≤ h^4 by positivity) using 1 <;> ring
  have hp : stepP C m D i h (h^6) (1/h^4) ≤ m * (3 * h^10) := by
    unfold stepP firstCost
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
    have ht : h^(16:ℕ) * (1/h^4) = h^12 := by field_simp
    rw [ht]
    have hs := pow_le_pow_of_le_one hh.le h1 (by decide : 10 ≤ 12)
    have hs' := mul_le_mul_of_nonneg_right (bound _ ha hu) (show 0 ≤ 2 * h^10 by positivity)
    linarith only [hs,hs']
  refine ⟨hd,?_⟩
  have hv' := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4*h^6 by positivity)
  have hu' := mul_le_mul_of_nonneg_right hx (show 0 ≤ h^9 by positivity)
  have he : (h * Real.sqrt h)^6 = h^9 := by
    rw [mul_pow,show Real.sqrt h ^ 6 = (Real.sqrt h ^ 2)^3 by ring,Real.sq_sqrt hh.le]
    ring
  rw [he]
  linarith only [hp,hv',hu']

theorem highBound {j : ℕ} {M d : ℝ} (hC : ∀ j, 1 ≤ C j) (hP : ∀ j, 1 ≤ P j)
    (hh : 0 < h) (h1 : h ≤ 1) (hm : 1 ≤ M)
    (hw : h * (32 * width i) ≤ 1) (hd : d ≤ h^4)
    (hg : h * gate C m D P j i ≤ 1) :
    P j * highCost C m 16 j (radius (i+1)) (innerRadius i) (outerRadius i)
      h D d (M * (1/h^4)) ≤ M * (1/(h * Real.sqrt h)^4) := by
  have hw' := width_pos i
  have hle : h^4 ≤ h := pow_le_of_le_one hh.le h1 (by decide)
  have hmarg : 1 / (2 * width i) ≤ innerRadius i - (radius (i+1) + d) := by
    have hw'' := (le_div_iff₀ (by positivity : 0 < 32 * width i)).mpr hw
    have e : 1 / (32 * width i) = 1 / width i / 32 ∧
        1 / (2 * width i) = 1 / width i / 2 := by constructor <;> field_simp
    rw [e.1] at hw''
    rw [e.2]
    linarith only [hw'',hd,hle,(width_eq i).2.2,hh]
  have hratio : ((j:ℝ)^2 / (innerRadius i - (radius (i+1) + d)))^j ≤
      ((j:ℝ)^2 * (2 * width i))^j := by
    have hma := lt_of_lt_of_le (by positivity) hmarg
    apply pow_le_pow_left₀ (by positivity)
    have hv := div_le_div_of_nonneg_left (sq_nonneg (j:ℝ)) (by positivity) hmarg
    simpa only [div_div_eq_mul_div,div_one] using hv
  have hp := zero_le_one.trans (hP j)
  obtain ⟨r₁,r₂,r₃,_⟩ := radius_bounds i
  have hr := rate_nonneg hC (by linarith : 0 ≤ innerRadius i) r₃ m (j+2)
  have hm' : 0 < M := by linarith
  have hn : 1 ≤ M * (1/h^4) :=
    one_le_mul_of_one_le_of_one_le hm ((one_le_div (by positivity)).mpr (by linarith))
  let N := M * (1/h^4) / h
  have hN : M * (1/h^4) ≤ N := le_div_self (by positivity) hh h1
  have hN' := hn.trans hN
  have hS : smoothingCost h D 16 * (M * (1/h^4)) ≤ cost D * N := by
    have hi := mul_le_mul_of_nonneg_right (smooth_cost hh h1 D)
      (show 0 ≤ N from zero_le_one.trans hN')
    convert hi using 1
    unfold N
    field_simp
  have hx : highCost C m 16 j (radius (i+1)) (innerRadius i) (outerRadius i)
      h D d (M * (1/h^4)) ≤ (1 + ((j:ℝ)^2 * (2 * width i))^j + 1 +
      rate C (innerRadius i) (outerRadius i) m (j+2) * cost D) * N := by
    unfold highCost interiorCost
    rw [add_mul,add_mul,add_mul,one_mul,mul_assoc (rate _ _ _ _ _) (cost _)]
    exact add_le_add (add_le_add (add_le_add hN' (hratio.trans
      (le_mul_of_one_le_right (by positivity) hN'))) hN) (mul_le_mul_of_nonneg_left hS hr)
  refine (mul_le_mul_of_nonneg_left hx hp).trans ?_
  rw [← mul_assoc]
  change gate C m D P j i * N ≤ _
  have hb := (le_div_iff₀ hh).mpr (by rwa [mul_comm] : gate C m D P j i * h ≤ 1)
  refine (mul_le_mul_of_nonneg_right hb (zero_le_one.trans hN')).trans ?_
  unfold N
  rw [mul_pow,show Real.sqrt h ^ 4 = (Real.sqrt h ^ 2)^2 by ring,Real.sq_sqrt hh.le]
  exact le_of_eq (by field_simp)

end Scale

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
