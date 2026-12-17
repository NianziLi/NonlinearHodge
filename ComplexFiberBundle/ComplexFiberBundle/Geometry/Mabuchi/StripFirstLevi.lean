import ComplexFiberBundle.Geometry.Mabuchi.StripStation
import ComplexFiberBundle.Geometry.Mabuchi.StripFirstBound

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {c : Patch n Y}
  {x : SpaceTime n} {h : Coord n} {f g : SpaceTime n → ℝ}
  {B : SpaceTime n →L[ℝ] ℝ} {R K M P : ℝ}

/-- The first spatial displacement inequality at a stationary maximum, evaluated
on the actual axis of the one-sided variation. -/
theorem strip_first_levi (hΩ : Kahler Ω) (hz : x.2 ∈ c.dom) (hh : h ≠ 0)
    (hf : DifferentiableAt ℝ f (x+(0,h)))
    (hm : IsLocalMax (fun u => f (x+(0,u)) -
      R * Real.sqrt (stripMetric Ω c x.2 0 u)) h)
    (hp : P = R * Real.sqrt (stripMetric Ω c x.2 0 h))
    (hM : 1 ≤ M) (hK : 10*M^2 ≤ K) (hB : ‖B‖ ≤ M)
    (ht : |slopePair 1 0 f g x (0,h) (1,0)| ≤ M)
    (hP : (100*M^3*(6*K*M)^2)*‖h‖ ≤ P) (hh₁ : ‖h‖ ≤ 1)
    (hA : ‖Ω c x.2‖ ≤ M)
    (hl : ∀ w, M⁻¹*‖w‖^2 ≤ Ω c x.2 w (Complex.I • w))
    (hu : ∀ w, Ω c x.2 w (Complex.I • w) ≤ M*‖w‖^2)
    (hv : ∀ w, Ω c (x.2+h) w (Complex.I • w) ≤
      Ω c x.2 w (Complex.I • w) + M*‖h‖*‖w‖^2)
    (r s : ℝ) (w : Coord n) (hne : r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0) :
    let ℓ := variationAxis K P 1 (slopePair 1 0 f g x (0,h)) B ((r,w),-s)
    2*Ω c (x.2+h) (w + ℓ • h) (Complex.I • (w + ℓ • h)) +
      P * (M*‖w‖^2 - 2*(r^2+s^2)) <
      2*(1+K*P)*Ω c x.2 w (Complex.I • w) := by
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hK₁ : 1 ≤ K := by nlinarith [sq_nonneg (M-1)]
  have hK' : 0 < K := zero_lt_one.trans_le hK₁
  have hR : 1 ≤ 6*K*M := by nlinarith [mul_le_mul_of_nonneg_left hM hK'.le]
  have hpos : 0 < P := by
    have := norm_pos_iff.mpr hh
    exact lt_of_lt_of_le (by positivity) hP
  have hG := (hΩ.1 c).2.2 x.2 hz
  have hsemi : RoofSemi (Ω c x.2) :=
    ⟨hG.1,hG.2.1,fun v => (mul_nonneg (inv_nonneg.mpr hM'.le) (sq_nonneg _)).trans (hl v)⟩
  have hs (v : Coord n) : slopePair 1 0 f g x (0,h) (0,v) =
      P * Ω c x.2 v (Complex.I • h) / Ω c x.2 h (Complex.I • h) := by
    rw [hp]
    simp only [slopePair,add_apply,smul_apply,smul_eq_mul,one_mul,zero_mul,add_zero]
    exact strip_stationary hΩ hz hh hf hm v
  have he := variationAxis_stationary hM hB hK₁ hpos.le hs ht r s w
  exact strip_first_bound (A := Ω c) (z := x.2) hM hK hR hpos hP hh₁ hsemi hA hl hu hv hne he

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
