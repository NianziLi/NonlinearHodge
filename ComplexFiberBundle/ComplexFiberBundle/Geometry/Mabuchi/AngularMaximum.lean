import ComplexFiberBundle.Geometry.Mabuchi.ShiftedTrial
import ComplexFiberBundle.Geometry.Mabuchi.StripImplicitTrace
import ComplexFiberBundle.Geometry.Mabuchi.StripAngle
import ComplexFiberBundle.Geometry.Mabuchi.StripWeight

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric Real

variable {x d : SpaceTime n} {f g B U : SpaceTime n → ℝ}
    {a b K p : ℝ} {ℓ : StripTangent n →L[ℝ] ℂ}

def weightedSpin (a b K p : ℝ) (f g B U : SpaceTime n → ℝ) (d : SpaceTime n)
    (q : SpaceTime n × ℂ) : ℝ :=
  weightRoot K (exp (B q.1 + p * log ‖1+q.2‖))
    (pairedValue a b f g q.1 (shiftBy d (1+q.2))) - U q.1

theorem spin_maximum (hK : 0 < K)
    (hm : IsLocalMax (weightedSpin a b K p f g B U d) (x,0)) :
    let P := exp (B x + K * weightRoot K (exp (B x)) (pairedValue a b f g x d))
    IsLocalMax (fun u : ℂ =>
      pairedValue a b f g x (shiftBy d (1+u)) - P * exp (p * log ‖1+u‖)) 0 := by
  let R := weightRoot K (exp (B x)) (pairedValue a b f g x d)
  have ht : Tendsto (fun u : ℂ => (x,u)) (𝓝 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  unfold IsLocalMax IsMaxFilter
  filter_upwards [ht.eventually hm] with u hu
  simp only [weightedSpin,add_zero,norm_one,log_one,mul_zero,shiftBy_one,sub_le_sub_iff_right] at hu
  have hu' := (weightRoot_le_iff hK (exp_pos _).le _ _).mp hu
  have he : R + exp (B x) * exp (K * R) = pairedValue a b f g x d :=
    weightRoot_eq hK (exp_pos _).le _
  simp only [add_zero,norm_one,log_one,mul_zero,exp_zero,mul_one,shiftBy_one,exp_add] at *
  unfold R at *
  linarith

theorem spin_derivative (hK : 0 < K) (hp : 0 < p)
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (hB : ContDiffAt ℝ ∞ B x)
    (hm : IsLocalMax (weightedSpin a b K p f g B U d) (x,0))
    (v : StripTangent n) :
    let P := exp (B x + K * weightRoot K (exp (B x)) (pairedValue a b f g x d))
    let L := variationAxis K P p (slopePair a b f g x d) (fderiv ℝ B x)
    fderiv ℝ (B ∘ Prod.fst : StripTangent n → ℝ) (x,0) v +
      p * (L v).re + K * fderiv ℝ (shiftedTrial a b f g x d L) (x,0) v = 0 := by
  intro P L
  have hP : 0 < P := exp_pos _
  have hi : (L v).re =
      -(p * (1+K*P))⁻¹ * (fderiv ℝ B x v.1 + K * slopePair a b f g x d v.1) := by
    unfold L variationAxis
    rw [axisLinear_re]
    rfl
  rw [shiftedTrial_deriv hf hg,shift_linear_stationary hf hg (spin_maximum hK hm)]
  have he : fderiv ℝ (B ∘ Prod.fst : StripTangent n → ℝ) (x,0) v =
      fderiv ℝ B x v.1 := by
    exact congrArg (fun A : StripTangent n →L[ℝ] ℝ => A v)
      (((hB.differentiableAt (by simp)).hasFDerivAt.comp (x,(0:ℝ))
        (ContinuousLinearMap.fst ℝ (SpaceTime n) ℝ).hasFDerivAt).fderiv)
  rw [he,hi]
  change _ + K * (_ + P*p*_) = 0
  field_simp
  ring

theorem phase_test
    {c : Patch n Y} (hp : 0 < p) (hK : 0 < K)
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (hB : ContDiffAt ℝ ∞ B x)
    (hm : IsLocalMax (weightedSpin a b K p f g B U d) (x,0))
    (hs : ∀ r s : ℝ, ∀ w : Coord n, (r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0) →
      let P := exp (B x + K * weightRoot K (exp (B x)) (pairedValue a b f g x d))
      let L := variationAxis K P p (slopePair a b f g x d) (fderiv ℝ B x)
      let T := fderiv ℝ (fderiv ℝ (shiftedTrial a b f g x d L)) (x,0)
      let H := fderiv ℝ (fderiv ℝ B) x
      P * (H (r,w) (r,w) + H (s,Complex.I • w) (s,Complex.I • w)) <
        (1+K*P) * (2 * Ω c x.2 w (Complex.I • w)) +
        T ((r,w),-s) ((r,w),-s) + T ((s,Complex.I • w),r) ((s,Complex.I • w),r)) :
    ∃ G : SpaceTime n → ℝ, ContDiffAt ℝ ∞ G x ∧ IsLocalMax (G-U) x ∧ StrictMixed Ω c G x := by
  let R := weightRoot K (exp (B x)) (pairedValue a b f g x d)
  let P := exp (B x + K*R)
  let L := variationAxis K P p (slopePair a b f g x d) (fderiv ℝ B x)
  let D := B ∘ (Prod.fst : StripTangent n → SpaceTime n)
  let T := shiftedTrial a b f g x d L
  let H := fun q : StripTangent n => exp (D q + p * log ‖1+L (q-(x,0))‖)
  let G := fun q : StripTangent n => weightRoot K (H q) (T q)
  have hd : ContDiffAt ℝ ∞ D (x,0) := hB.comp _ contDiffAt_fst
  have ht : ContDiffAt ℝ ∞ T (x,0) := shiftedTrial_smooth hf hg
  have hl : ContDiffAt ℝ ∞ (fun q => 1 + L (q-(x,0))) (x,0) :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const))
  have hn : 1 + L ((x,0) - (x,0)) ≠ 0 := by simp
  have hh : ContDiffAt ℝ ∞ H (x,0) :=
    (hd.add (contDiffAt_const.mul ((hl.norm ℝ hn).log (norm_ne_zero_iff.mpr hn)))).exp
  have hG : ContDiffAt ℝ ∞ G (x,0) :=
    (contDiffAt_weightRoot hK (show 0 < H (x,0) from exp_pos _) (T (x,0))).comp
      (f := fun q => (H q,T q)) (x,0) (hh.prodMk ht)
  have he : G (x,0) = R := by
    simp [G,H,T,R,D,shiftedTrial_eq]
  have hgmax : IsLocalMax (fun q => G q - U q.1) (x,0) := by
    have hc : Continuous (fun q : StripTangent n => (q.1,L (q-(x,0)))) := by fun_prop
    have hu' := hc.continuousAt (x := (x,0))
    rw [ContinuousAt] at hu'
    have ht' : Tendsto (fun q : StripTangent n => (q.1,L (q-(x,0)))) (𝓝 (x,0)) (𝓝 (x,0)) := by
      simpa only [sub_self,map_zero] using hu'
    unfold IsLocalMax IsMaxFilter
    filter_upwards [ht'.eventually hm] with q hq
    simpa [G,H,D,T,shiftedTrial_eq,weightedSpin] using hq
  refine strip_angle_eliminate hG hgmax ?_
  intro r s w hn'
  let v := ((r,w),-s)
  let u := ((s,Complex.I • w),r)
  have eq : ∀ᶠ q in 𝓝 (x,0),
      G q + exp (D q + p * log ‖1 + L (q-(x,0))‖ + K * G q) = T q := by
    filter_upwards with q
    rw [exp_add]
    exact weightRoot_eq hK (by exact (exp_pos _).le) _
  have ht₀ := strip_implicit_trace (ℓ := L) (v := v) (w := u)
    (ht.of_le (by simp)) (hG.of_le (by simp)) (hd.of_le (by simp)) hK.le eq
    (axisLinear_complex _ _ _ _) (spin_derivative hK hp hf hg hB hm v)
    (spin_derivative hK hp hf hg hB hm u)
  have hD (q : StripTangent n) : fderiv ℝ (fderiv ℝ D) (x,0) q q =
      fderiv ℝ (fderiv ℝ B) x q.1 q.1 := by
    have ec : offset (ContinuousLinearMap.fst ℝ (SpaceTime n) ℝ) (x,0) x = Prod.fst := by
      funext y
      change x + (y.1 - x) = y.1
      abel
    have ew := offset_hessian (ContinuousLinearMap.fst ℝ (SpaceTime n) ℝ) (x,0) hB q
    rw [ec] at ew
    exact ew
  rw [he,hD,hD] at ht₀
  have hP : 0 < P := exp_pos _
  have hh' := hs r s w hn'
  apply pos_of_mul_pos_right _ (show 0 ≤ 1+K*P by positivity)
  change 0 < (1+K*P) * (2 * Ω c x.2 w (Complex.I • w) +
    fderiv ℝ (fderiv ℝ G) (x,0) v v + fderiv ℝ (fderiv ℝ G) (x,0) u u)
  change (1+K*P)*_ = _ - P*_ at ht₀
  change P*_ < (1+K*P)*_ + fderiv ℝ (fderiv ℝ T) (x,0) v v +
    fderiv ℝ (fderiv ℝ T) (x,0) u u at hh'
  linarith only [ht₀,hh']

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
