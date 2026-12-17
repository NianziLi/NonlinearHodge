import ComplexFiberBundle.Geometry.Mabuchi.OrbitAverageBound
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set Filter MeasureTheory
namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
open OrbitMinimum

set_option maxHeartbeats 2400000
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
  {ν μ ρ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
  {d r : Y → ℝ}

/-- Density transport applies also to endpoint velocities, which need
only be measurable. -/
theorem density_transport (hd : RelativeDensity ν μ d)
    (hp : ∀ y, 0 < d y) (v : Y → ℝ) :
    (∫ y, v y ∂μ) = ∫ y, d y * v y ∂ν := by
  let R := fun y => ENNReal.ofReal (d y)
  have hR : Measurable R := hd.1.measurable.ennreal_ofReal
  have hfin : IsFiniteMeasure (ν.withDensity R) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simpa only [R,← ofReal_integral_eq_lintegral_ofReal (compactIntegral (ν := ν) hd.1)
      (Eventually.of_forall (fun y => (hp y).le))] using
      (ENNReal.ofReal_lt_top (r := ∫ y, d y ∂ν))
  have transfer (w : Y → ℝ) :
      (∫ y, w y ∂ν.withDensity R) = ∫ y, d y * w y ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hR
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [R, ENNReal.toReal_ofReal (hp _).le,smul_eq_mul]
  have he : μ = ν.withDensity R := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    exact (hd.2 f f.continuous).trans (transfer f).symm
  rw [he]
  exact transfer v

omit [HasOuterApproxClosed Y] in
theorem weighted_velocity {F v : Y → ℝ} (hF : Continuous F)
    (hv : AEStronglyMeasurable v ν) {M : ℝ} (hb : ∀ y, |v y| ≤ M) :
    Integrable (fun y => F y * v y) ν := by
  refine ((compactIntegral (ν := ν) hF.abs).mul_const M).mono'
    (hF.aestronglyMeasurable.mul hv) ?_
  exact Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _))

/-- Pair a negative-time scalar curvature perturbation with any uniformly
bounded velocity. The target volume μ and the perturbed volume ρ have
densities d and r with respect to the unperturbed volume ν. -/
theorem negative_time_pairing (hd : RelativeDensity ν μ d) (hp : ∀ y, 0 < d y)
    (hr : RelativeDensity ν ρ r) (hrp : ∀ y, 0 < r y)
    {F L v : Y → ℝ} (hF : Continuous F) (hL : Continuous L)
    (hv : AEStronglyMeasurable v ν) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ y, |v y| ≤ M)
    {s δ : ℝ} (hs : 0 < s)
    (hres : (∫ y, |F y * r y - (-s) * L y| ∂ν) ≤ δ * s)
    (hdiff : (∫ y, |d y - 1 - L y| ∂ν) ≤ δ)
    (hden : (∫ y, |r y - 1| ∂ν) ≤ δ) :
    |(∫ y, F y * v y ∂ρ) + s * ((∫ y, v y ∂μ) - (∫ y, v y ∂ρ))| ≤
      s * (3 * M * δ) := by
  rw [density_transport hr hrp,density_transport hd hp,density_transport hr hrp v]
  have ht : (fun y => r y * (F y * v y)) = fun y => r y * F y * v y :=
    funext fun _ => (mul_assoc _ _ _).symm
  have iw : Integrable (fun y => r y * F y * v y) ν :=
    weighted_velocity (hr.1.mul hF) hv hb
  have ix : Integrable (fun y => s * (d y * v y - r y * v y)) ν :=
    ((weighted_velocity hd.1 hv hb).sub (weighted_velocity hr.1 hv hb)).const_mul s
  rw [ht,← integral_sub (weighted_velocity hd.1 hv hb) (weighted_velocity hr.1 hv hb),
    ← integral_const_mul,← integral_add iw ix]
  let a := fun y => |F y * r y - (-s) * L y|
  let b := fun y => |d y - 1 - L y|
  let c := fun y => |r y - 1|
  have ia : Integrable a ν := compactIntegral ((hF.mul hr.1).sub
    (continuous_const.mul hL : Continuous (fun y => -s * L y))).abs
  have ib : Integrable b ν := compactIntegral ((hd.1.sub continuous_const).sub hL :
    Continuous (fun y => d y - 1 - L y)).abs
  have ic : Integrable c ν := compactIntegral ((hr.1.sub continuous_const) :
    Continuous (fun y => r y - 1)).abs
  have i : Integrable (fun y => a y + s * (b y + c y)) ν :=
    ia.add ((ib.add ic).const_mul s)
  have est (y : Y) :
      |r y * F y * v y + s * (d y * v y - r y * v y)| ≤
      (a y + s * (b y + c y)) * M := by
    rw [show r y * F y * v y + s * (d y * v y - r y * v y) =
      ((F y * r y - (-s) * L y) + s * ((d y - 1 - L y) - (r y - 1))) * v y by ring,
      abs_mul]
    refine mul_le_mul ?_ (hb y) (abs_nonneg _) (by dsimp [a,b,c]; positivity)
    apply (abs_add_le _ _).trans
    unfold a b c
    rw [abs_mul,abs_of_pos hs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_sub _ _) hs.le)
  have it : Integrable (fun y => r y * F y * v y + s * (d y * v y - r y * v y)) ν := iw.add ix
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono it.abs (i.mul_const M) est).trans ?_)
  have icb : Integrable (fun y => s * (b y + c y)) ν := (ib.add ic).const_mul s
  rw [integral_mul_const,integral_add ia icb,integral_const_mul,
    integral_add ib ic]
  apply le_trans (mul_le_mul_of_nonneg_right
    (add_le_add hres (mul_le_mul_of_nonneg_left (add_le_add hdiff hden) hs.le)) hm)
  exact le_of_eq (by ring)

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
