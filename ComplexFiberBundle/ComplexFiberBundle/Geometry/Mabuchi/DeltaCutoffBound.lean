import Mathlib

noncomputable section
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000

/-- The scalar inequality used after adding the zero-integral Laplacian
of the geodesic acceleration. Only the active part of the cutoff is
charged against the mixed trace. -/
theorem cutoff_bound {k S c P X L R T N b C n E δ a H d : ℝ}
    (hc : 0 ≤ c) (hP : 0 ≤ P) (hC : 0 ≤ C) (hn : 0 ≤ n)
    (hT : 0 ≤ T) (hN : -C * b ≤ N) (hR : -(C * T) ≤ R)
    (ha : 0 ≤ a) (h1 : a ≤ 1) (hE : a * c ≤ δ * E)
    (hL : L = -S - R) (hX : -c * L ≤ X)
    (hH : (a-1) * (X + (1/2:ℝ) * P - 2*N + C * (c - 2*b)) ≤ H)
    (hd : (a-1) * (L + C * (n-T)) ≤ d) :
    -((|k| + C*(n+1)) * c + (δ*E*C) * T) ≤
      (k-S)*c + (1/2:ℝ)*P + X + H + c*d := by
  have h0 : 0 ≤ X + c * L + (1/2:ℝ) * P := by linarith
  have h2 : 0 ≤ 2*(N+C*b) + c*(R+C*T) := by
    have hp := mul_nonneg hc (show 0 ≤ R+C*T by linarith)
    linarith
  have h3 : -(δ*E*C) * T ≤ a*c*R := by
    calc
      _ ≤ -(a*c*C) * T := by gcongr
      _ = a*c*(-(C*T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  have h4 : 0 ≤ a * (C*(n+1)*c) := by positivity
  have h5 := mul_nonneg (sub_nonneg.mpr h1) h2
  have h6 := mul_le_mul_of_nonneg_right (neg_le_abs k) hc
  have h7 := mul_nonneg ha h0
  have h8 := mul_le_mul_of_nonneg_left hd hc
  rw [hL] at h7 h8
  linarith only [h3,h4,h5,h6,h7,h8,hH]

/-- Where the cutoff is active the density has a fixed lower bound.
This makes the error independent of all second derivative estimates
for the approximating path. -/
theorem active_bound {a F c A C u M δ : ℝ} (hC : 0 ≤ C) (hu : u ≤ M)
    (hd : 0 ≤ δ) (hc : c = δ * Real.exp (-F)) (ha : a ≤ 1)
    (hoff : F + C * u + A ≤ -2 → a = 0) :
    a * c ≤ δ * Real.exp (A + C*M + 2) := by
  rw [hc]
  by_cases h : F + C * u + A ≤ -2
  · rw [hoff h, zero_mul]
    positivity
  refine (mul_le_of_le_one_left (by positivity) ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ hd
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hu hC]

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
