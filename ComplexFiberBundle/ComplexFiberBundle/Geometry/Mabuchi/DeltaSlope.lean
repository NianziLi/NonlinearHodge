import Mathlib

noncomputable section
open MeasureTheory Set
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

/-- Integrate the local slope bound. The transport term W cancels the
volume derivative c d, and the two divergence terms have mean zero. -/
theorem integral_slope_lower {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {k C n δ E V : ℝ} {S c T P X H Z W d : Y → ℝ}
    (hpt : ∀ y, -((|k| + C * (n + 1)) * c y + (δ * E * C) * T y) ≤
      (k - S y) * c y + (1/2:ℝ) * P y + X y + (H y + Z y + W y) + c y * d y)
    (hc : Integrable c ν) (hT : Integrable T ν)
    (hSc : Integrable (fun y => (k - S y) * c y) ν)
    (hP : Integrable P ν) (hX : Integrable X ν)
    (hH : Integrable H ν) (hZ : Integrable Z ν) (hW : Integrable W ν)
    (hcd : Integrable (fun y => c y * d y) ν)
    (ic : (∫ y, c y ∂ν) = δ * V) (iT : (∫ y, T y ∂ν) = n * V)
    (iX : (∫ y, X y ∂ν) = 0) (iZ : (∫ y, Z y ∂ν) = 0)
    (iW : (∫ y, W y ∂ν) = -(∫ y, c y * d y ∂ν)) :
    -((|k| + C * (n + 1) + E * C * n) * V) * δ ≤
      (∫ y, (k - S y) * c y ∂ν) + (1/2:ℝ) * (∫ y, P y ∂ν) + (∫ y, H y ∂ν) := by
  have ha := hc.const_mul (|k| + C * (n + 1))
  have hb := hT.const_mul (δ * E * C)
  have hp := hP.const_mul (1/2:ℝ)
  have hu₀ : Integrable (fun y => (k - S y) * c y + (1/2:ℝ) * P y) ν :=
    hSc.add hp
  have hu : Integrable (fun y => (k - S y) * c y + (1/2:ℝ) * P y + X y) ν :=
    hu₀.add hX
  have hv₀ : Integrable (fun y => H y + Z y) ν := hH.add hZ
  have hv : Integrable (fun y => H y + Z y + W y) ν := hv₀.add hW
  have huv : Integrable (fun y =>
      (k - S y) * c y + (1/2:ℝ) * P y + X y + (H y + Z y + W y)) ν := hu.add hv
  have hi : (∫ y, -((|k| + C * (n + 1)) * c y + (δ * E * C) * T y) ∂ν) ≤
      ∫ y, (k - S y) * c y + (1/2:ℝ) * P y + X y + (H y + Z y + W y) + c y * d y ∂ν :=
    integral_mono (ha.add hb).neg (huv.add hcd) hpt
  rw [integral_neg,integral_add ha hb,integral_const_mul,integral_const_mul,
    integral_add huv hcd,integral_add hu hv,integral_add hu₀ hX,
    integral_add hSc hp,integral_const_mul,integral_add hv₀ hW,
    integral_add hH hZ,ic,iT,iX,iZ,iW] at hi
  convert hi using 1 <;> ring

/-- A lower bound on the interior derivative controls the loss from
the initial value to the endpoint. -/
theorem slope_endpoint {f a : ℝ → ℝ} {K δ : ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (a t) t)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, -K * δ ≤ a t) :
    f 0 ≤ f 1 + K * δ := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f a zero_lt_one hc hd
  rw [sub_zero,div_one] at he
  linarith only [he,h t ht]

/-- For the constant speed δ V one has the exact endpoint identity. -/
theorem velocity_endpoint_eq {f : ℝ → ℝ} {V δ : ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (δ * V) t) :
    f 1 = f 0 + V * δ := by
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => δ * V) zero_lt_one hc hd
  rw [sub_zero,div_one] at he
  linarith only [he]

theorem velocity_endpoint {f : ℝ → ℝ} {V δ : ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (δ * V) t) :
    f 1 ≤ f 0 + V * δ :=
  (velocity_endpoint_eq hc hd).le

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
