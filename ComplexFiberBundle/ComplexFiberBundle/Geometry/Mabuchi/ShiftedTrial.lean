import ComplexFiberBundle.Geometry.Mabuchi.StripLineJets
import ComplexFiberBundle.Geometry.Mabuchi.ShiftDerivatives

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


variable {x d : SpaceTime n} {f g : SpaceTime n → ℝ}
    {a b : ℝ} {ℓ : StripTangent n →L[ℝ] ℂ}

def shiftedTrial (a b : ℝ) (f g : SpaceTime n → ℝ) (x d : SpaceTime n)
    (ℓ : StripTangent n →L[ℝ] ℂ) (q : StripTangent n) : ℝ :=
  a * f (offset (plusDirection d ℓ) (x,0) (x+d) q) +
    b * g (offset (minusDirection d ℓ) (x,0) (x-d) q)

theorem shiftedTrial_eq (a b : ℝ) (f g : SpaceTime n → ℝ) (x d : SpaceTime n)
    (ℓ : StripTangent n →L[ℝ] ℂ) (q : StripTangent n) :
    shiftedTrial a b f g x d ℓ q =
      pairedValue a b f g q.1 (shiftBy d (1 + ℓ (q-(x,0)))) := by
  rw [← shiftLinear_apply,map_add,shiftLinear_apply d 1,shiftBy_one]
  unfold shiftedTrial pairedValue
  have hp : offset (plusDirection d ℓ) (x,0) (x+d) q =
      q.1 + (d + shiftLinear d (ℓ (q-(x,0)))) := by
    change x+d + ((q.1-x) + shiftLinear d (ℓ (q-(x,0)))) = _
    abel
  have hm : offset (minusDirection d ℓ) (x,0) (x-d) q =
      q.1 - (d + shiftLinear d (ℓ (q-(x,0)))) := by
    change x-d + ((q.1-x) - shiftLinear d (ℓ (q-(x,0)))) = _
    abel
  rw [hp,hm]

theorem shiftedTrial_smooth
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d)) :
    ContDiffAt ℝ ∞ (shiftedTrial a b f g x d ℓ) (x,0) := by
  have hp : ContDiffAt ℝ ∞ (f ∘ offset (plusDirection d ℓ) (x,0) (x+d)) (x,0) :=
    (show ContDiffAt ℝ ∞ f (offset (plusDirection d ℓ) (x,0) (x+d) (x,0)) by simpa only [offset_self] using hf).comp _ (offset_smooth _ _ _).contDiffAt
  have hm : ContDiffAt ℝ ∞ (g ∘ offset (minusDirection d ℓ) (x,0) (x-d)) (x,0) :=
    (show ContDiffAt ℝ ∞ g (offset (minusDirection d ℓ) (x,0) (x-d) (x,0)) by simpa only [offset_self] using hg).comp _ (offset_smooth _ _ _).contDiffAt
  exact (contDiffAt_const.mul hp).add (contDiffAt_const.mul hm)

theorem shiftedTrial_deriv
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (v : StripTangent n) :
    fderiv ℝ (shiftedTrial a b f g x d ℓ) (x,0) v =
      slopePair a b f g x d v.1 +
      (a * fderiv ℝ f (x+d) (shiftBy d (ℓ v)) - b * fderiv ℝ g (x-d) (shiftBy d (ℓ v))) := by
  have hp := offset_comp_deriv (plusDirection d ℓ) (x,(0:ℝ)) hf
  have hm := offset_comp_deriv (minusDirection d ℓ) (x,(0:ℝ)) hg
  have dp : HasFDerivAt (f ∘ offset (plusDirection d ℓ) (x,0) (x+d))
      ((fderiv ℝ f (x+d)).comp (plusDirection d ℓ)) (x,0) := by
    rw [← hp]
    exact ((show DifferentiableAt ℝ f (offset (plusDirection d ℓ) (x,0) (x+d) (x,0)) by
      simpa only [offset_self] using hf.differentiableAt (by simp)).comp _
      ((offset_smooth _ _ _).differentiable (by simp) _)).hasFDerivAt
  have dm : HasFDerivAt (g ∘ offset (minusDirection d ℓ) (x,0) (x-d))
      ((fderiv ℝ g (x-d)).comp (minusDirection d ℓ)) (x,0) := by
    rw [← hm]
    exact ((show DifferentiableAt ℝ g (offset (minusDirection d ℓ) (x,0) (x-d) (x,0)) by
      simpa only [offset_self] using hg.differentiableAt (by simp)).comp _
      ((offset_smooth _ _ _).differentiable (by simp) _)).hasFDerivAt
  have ht : fderiv ℝ (shiftedTrial a b f g x d ℓ) (x,0) =
      a • (fderiv ℝ f (x+d)).comp (plusDirection d ℓ) +
        b • (fderiv ℝ g (x-d)).comp (minusDirection d ℓ) :=
    ((dp.const_smul a).add (dm.const_smul b)).fderiv
  rw [ht]
  simp [slopePair,plusDirection,minusDirection]
  ring

theorem shiftedTrial_hessian
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (v : StripTangent n) :
    fderiv ℝ (fderiv ℝ (shiftedTrial a b f g x d ℓ)) (x,0) v v =
      a * fderiv ℝ (fderiv ℝ f) (x+d) (plusDirection d ℓ v) (plusDirection d ℓ v) +
      b * fderiv ℝ (fderiv ℝ g) (x-d) (minusDirection d ℓ v) (minusDirection d ℓ v) := by
  have hp : ContDiffAt ℝ ∞ (f ∘ offset (plusDirection d ℓ) (x,0) (x+d)) (x,0) :=
    (show ContDiffAt ℝ ∞ f (offset (plusDirection d ℓ) (x,0) (x+d) (x,0)) by simpa only [offset_self] using hf).comp _ (offset_smooth _ _ _).contDiffAt
  have hm : ContDiffAt ℝ ∞ (g ∘ offset (minusDirection d ℓ) (x,0) (x-d)) (x,0) :=
    (show ContDiffAt ℝ ∞ g (offset (minusDirection d ℓ) (x,0) (x-d) (x,0)) by simpa only [offset_self] using hg).comp _ (offset_smooth _ _ _).contDiffAt
  exact (weighted_hessian hp hm a b v).trans
    (congrArg₂ (· + ·) (congrArg (a * ·) (offset_hessian _ _ hf v))
      (congrArg (b * ·) (offset_hessian _ _ hg v)))
theorem shift_linear_stationary {P p : ℝ}
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (hm : IsLocalMax (fun u : ℂ =>
      pairedValue a b f g x (shiftBy d (1+u)) - P*Real.exp (p*Real.log ‖1+u‖)) 0)
    (u : ℂ) :
    a * fderiv ℝ f (x+d) (shiftBy d u) - b * fderiv ℝ g (x-d) (shiftBy d u) =
      P*p*u.re := by
  let ρ := fun t : ℝ => (1:ℂ) + t • u
  have hr : HasDerivAt ρ u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add (1:ℂ))
  have hr0 : ρ 0 = 1 := by simp [ρ]
  have hs : HasDerivAt (fun t => shiftBy d (ρ t)) (shiftBy d u) 0 := by
    simpa only [Function.comp_def,shiftLinear_apply] using
      ((shiftLinear d).hasFDerivAt.comp_hasDerivAt (0:ℝ) hr)
  have h1 : HasDerivAt (fun t => f (x + shiftBy d (ρ t)))
      (fderiv ℝ f (x+d) (shiftBy d u)) 0 := by
    simpa only [Function.comp_def,hr0,shiftBy_one] using
      ((show DifferentiableAt ℝ f (x + shiftBy d (ρ 0)) by
        simpa only [hr0,shiftBy_one] using hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (0:ℝ) (hs.const_add x))
  have h2 : HasDerivAt (fun t => g (x - shiftBy d (ρ t)))
      (-(fderiv ℝ g (x-d) (shiftBy d u))) 0 := by
    simpa only [Function.comp_def,hr0,shiftBy_one,map_neg] using
      ((show DifferentiableAt ℝ g (x - shiftBy d (ρ 0)) by
        simpa only [hr0,shiftBy_one] using hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (0:ℝ) (hs.const_sub x))
  have hlog : HasDerivAt (fun t => Real.log ‖ρ t‖) u.re 0 := by
    simpa [ρ,Complex.real_smul] using (LineJet.log_affine u).first.self_of_nhds
  have h0 := (((h1.const_mul a).add (h2.const_mul b)).sub
    ((hlog.const_mul p).exp.const_mul P))
  have h' : IsLocalMax (fun t : ℝ => a*f (x + shiftBy d (ρ t)) +
      b*g (x - shiftBy d (ρ t)) - P*Real.exp (p*Real.log ‖ρ t‖)) 0 := by
    have hh : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 (0:ℂ)) := by
      have hn : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 ((0:ℝ) • u)) :=
        (continuousAt_id.smul continuousAt_const : ContinuousAt (fun t : ℝ => t • u) 0).tendsto
      rwa [zero_smul] at hn
    unfold IsLocalMax IsMaxFilter
    filter_upwards [hh.eventually hm] with t ht
    simpa [pairedValue,ρ] using ht
  have := h'.hasDerivAt_eq_zero h0
  simp only [hr0,norm_one,Real.log_one,mul_zero,Real.exp_zero,one_mul] at this
  linarith

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
