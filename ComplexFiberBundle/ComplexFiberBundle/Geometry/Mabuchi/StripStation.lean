import ComplexFiberBundle.Geometry.Mabuchi.StripContract
import ComplexFiberBundle.Geometry.Mabuchi.ShiftDerivatives
import ComplexFiberBundle.Geometry.Mabuchi.StripMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {c : Patch n Y}
  {x : SpaceTime n} {h : Coord n} {f : SpaceTime n → ℝ} {R : ℝ}

private theorem station_spatial (hΩ : Kahler Ω) (hz : x.2 ∈ c.dom) (hh : h ≠ 0)
    (hf : DifferentiableAt ℝ f (x + (0,h)))
    (hm : IsLocalMax (fun u => f (x+(0,u)) - R * Real.sqrt (Ω c x.2 u (Complex.I • u))) h)
    (w : Coord n) :
    fderiv ℝ f (x+(0,h)) (0,w) =
      R * Real.sqrt (Ω c x.2 h (Complex.I • h)) * Ω c x.2 w (Complex.I • h) /
        Ω c x.2 h (Complex.I • h) := by
  let G := Ω c x.2
  have hG := (hΩ.1 c).2.2 x.2 hz
  have hpos : 0 < G h (Complex.I • h) := hG.2.2.1 h hh
  have hsym : G h (Complex.I • w) = G w (Complex.I • h) := by
    have h₁ := hG.1 (h + Complex.I • w)
    simp only [map_add,add_apply,hG.1,zero_add,add_zero] at h₁
    have h₂ := hG.2.1 w (Complex.I • h)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at h₂
    unfold G
    linarith
  let A := ContinuousLinearMap.inr ℝ ℝ (Coord n)
  let L := fderiv ℝ f (x + (0,h))
  have hf' : HasFDerivAt (fun u => f (x + (0,u))) (L.comp A) h :=
    hf.hasFDerivAt.comp h (A.hasFDerivAt.const_add x)
  let J := Complex.I • ContinuousLinearMap.id ℝ (Coord n)
  have hQ : HasFDerivAt (fun u => G u (Complex.I • u))
      ((G h).comp J + G.flip (J h)) h :=
    G.hasFDerivAt.clm_apply J.hasFDerivAt
  have hP := (hQ.sqrt hpos.ne').const_mul R
  have he := (hf'.sub hP).fderiv.symm.trans hm.fderiv_eq_zero
  have hw := congrArg (fun D : Coord n →L[ℝ] ℝ => D w) he
  change L (0,w) - R * ((1 / (2 * Real.sqrt (G h (Complex.I • h)))) *
    (G h (Complex.I • w) + G w (Complex.I • h))) = 0 at hw
  rw [hsym] at hw
  change L (0,w) = R * Real.sqrt (G h (Complex.I • h)) * G w (Complex.I • h) /
    G h (Complex.I • h)
  rw [sub_eq_zero.mp hw]
  have hp := Real.sqrt_pos.mpr hpos
  field_simp
  rw [Real.sq_sqrt hpos.le]
  ring

/-- A maximum for the displaced spatial argument determines every spatial
component of the derivative in the original Kähler metric. -/
theorem strip_stationary (hΩ : Kahler Ω) (hz : x.2 ∈ c.dom) (hh : h ≠ 0)
    (hf : DifferentiableAt ℝ f (x + (0,h)))
    (hm : IsLocalMax (fun u => f (x+(0,u)) -
      R * Real.sqrt (stripMetric Ω c x.2 0 u)) h) (w : Coord n) :
    fderiv ℝ f (x+(0,h)) (0,w) =
      R * Real.sqrt (stripMetric Ω c x.2 0 h) * Ω c x.2 w (Complex.I • h) /
        Ω c x.2 h (Complex.I • h) := by
  simp only [stripMetric,zero_pow (by decide : 2 ≠ 0),zero_add] at hm ⊢
  exact station_spatial hΩ hz hh hf hm w

variable {G : Bilinear n} {A B : SpaceTime n →L[ℝ] ℝ} {K P M : ℝ}

private theorem station_axis_component (hM : 1 ≤ M) (hB : ‖B‖ ≤ M)
    (hK : 1 ≤ K) (ha : |A (1,0)| ≤ M) (r : ℝ) (w : Coord n) :
    |B (r,w) + K*r*A (1,0)| ≤ 2*K*M*(|r|+‖w‖) := by
  have hM' : 0 ≤ M := zero_le_one.trans hM
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have h₁ : |B (r,w)| ≤ K*M*(|r|+‖w‖) := by
    have he : ‖(r,w)‖ ≤ |r| + ‖w‖ := by
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    rw [← Real.norm_eq_abs]
    exact (B.le_opNorm _).trans
      (mul_le_mul (hB.trans (le_mul_of_one_le_left hM' hK)) he (norm_nonneg _) (by positivity))
  have h₂ : |K*r*A (1,0)| ≤ K*M*(|r|+‖w‖) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hK',mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha hK')
      (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _) (by positivity)
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])

private theorem station_remainder_bound (hM : 1 ≤ M) (hB : ‖B‖ ≤ M)
    (hK : 1 ≤ K) (hP : 0 ≤ P) (ha : |A (1,0)| ≤ M)
    (r s : ℝ) (w : Coord n) :
    ‖(-((1+K*P)⁻¹ : ℝ) : ℂ) * (((B (r,w) + K*r*A (1,0) : ℝ) : ℂ) -
      Complex.I * (B (s,Complex.I • w) + K*s*A (1,0) : ℝ))‖ ≤
      6*K*M*(|r|+|s|+‖w‖) := by
  have hM' : 0 ≤ M := zero_le_one.trans hM
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have hd : |(1+K*P)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hK' hP))
  have h₁ := station_axis_component hM hB hK ha r w
  have h₂ := station_axis_component hM hB hK ha s (Complex.I • w)
  rw [norm_smul,Complex.norm_I,one_mul] at h₂
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hd).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [h₁,h₂,show 0 ≤ K*M*|r| by positivity,
    show 0 ≤ K*M*|s| by positivity,show 0 ≤ K*M*‖w‖ by positivity]

/-- After subtracting the spatial displacement term prescribed by stationarity,
only the bounded coefficients and the time component of the derivative remain. -/
theorem variationAxis_stationary (hM : 1 ≤ M) (hB : ‖B‖ ≤ M)
    (hK : 1 ≤ K) (hP : 0 ≤ P)
    (hA : ∀ w, A (0,w) = P * G w (Complex.I • h) / G h (Complex.I • h))
    (ha : |A (1,0)| ≤ M) (r s : ℝ) (w : Coord n) :
    ‖variationAxis K P 1 A B ((r,w),-s) + ((K*P/(1+K*P) : ℝ) : ℂ) * stripProj G h w‖ ≤
      6*K*M*(|r|+|s|+‖w‖) := by
  have hA' (t : ℝ) (v : Coord n) :
      A (t,v) = t * A (1,0) + P * G v (Complex.I • h) / G h (Complex.I • h) := by
    have e : (t,v) = t • ((1,0) : SpaceTime n) + (0,v) := by simp [Prod.smul_mk]
    rw [e,map_add,map_smul,smul_eq_mul,hA v]
  have e : variationAxis K P 1 A B ((r,w),-s) +
      ((K*P/(1+K*P) : ℝ) : ℂ) * stripProj G h w =
      (-((1+K*P)⁻¹ : ℝ) : ℂ) * (((B (r,w) + K*r*A (1,0) : ℝ) : ℂ) -
        Complex.I * (B (s,Complex.I • w) + K*s*A (1,0) : ℝ)) := by
    unfold variationAxis stripProj
    rw [axisLinear_apply]
    simp only [one_mul,neg_neg,add_apply,smul_apply,smul_eq_mul,hA' r w,hA' s (Complex.I • w)]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [e]
  exact station_remainder_bound hM hB hK hP ha r s w

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
