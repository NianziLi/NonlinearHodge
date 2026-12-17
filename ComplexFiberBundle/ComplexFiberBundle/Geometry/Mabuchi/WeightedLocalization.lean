import ComplexFiberBundle.Geometry.Mabuchi.BergmanWirtinger
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {φ : Coord n → ℝ} {f : Coord n → ℂ}

theorem weighted_aestronglyMeasurable (hp : ContDiff ℝ ∞ φ)
    (hf : MemLp f 2 (volume.withDensity (fun z => ENNReal.ofReal (weight φ z)))) :
    AEStronglyMeasurable f volume := by
  have hw : Continuous (weight φ) := hp.continuous.neg.rexp
  have ha : volume ≪ volume.withDensity (fun z => ENNReal.ofReal (weight φ z)) :=
    withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (weight_pos φ z)).ne')
  exact hf.aestronglyMeasurable.mono_ac ha

/-- After multiplication by the density and a compactly supported test,
the ordinary square norm is integrable for Lebesgue measure. -/
theorem localized_memLp (hp : ContDiff ℝ ∞ φ)
    (hf : MemLp f 2 (volume.withDensity (fun z => ENNReal.ofReal (weight φ z))))
    {χ : Coord n → ℂ} (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    MemLp (fun z => f z * (weight φ z : ℂ) * conj (χ z)) 2 volume := by
  have hw : Continuous (weight φ) := hp.continuous.neg.rexp
  have hwc : Continuous (fun z => (weight φ z : ℂ)) := Complex.continuous_ofReal.comp hw
  have hcc : Continuous (fun z => conj (χ z)) := Complex.continuous_conj.comp hc.continuous
  have hm : AEStronglyMeasurable (fun z => f z * (weight φ z : ℂ) * conj (χ z)) volume :=
    ((weighted_aestronglyMeasurable hp hf).mul hwc.aestronglyMeasurable).mul hcc.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have h₁ := (integrable_withDensity_iff hw.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  have h₂ : Integrable (fun z => ‖f z‖ ^ 2 * weight φ z) volume := by
    simpa only [ENNReal.toReal_ofReal (weight_pos φ _).le] using h₁
  let u := fun z => weight φ z * ‖χ z‖ ^ 2
  have hu : Continuous u := hw.mul (hc.continuous.norm.pow 2)
  have hk' : HasCompactSupport u := by
    have hs : HasCompactSupport (fun z => ‖χ z‖ ^ 2) :=
      hk.comp_left (g := fun w => ‖w‖ ^ 2) (by simp)
    exact hs.mul_left
  obtain ⟨C,hC⟩ := hk'.exists_bound_of_continuous hu
  refine (h₂.mul_bdd hu.aestronglyMeasurable (ae_of_all _ hC)).congr ?_
  filter_upwards with z
  dsimp only [u]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos φ z),
    Complex.norm_conj]
  ring

/-- Continuous representatives on open sets agree on overlaps as soon
as they represent the same Lebesgue almost everywhere class. -/
private theorem glue_patches
    (h : ∀ x : Coord n, ∃ g : Coord n → ℂ, ContDiff ℝ ∞ g ∧
      f =ᵐ[volume.restrict (Metric.ball x 1)] g) :
    ∃ F : Coord n → ℂ, ContDiff ℝ ∞ F ∧ f =ᵐ[volume] F := by
  choose g hg he using h
  let U (x : Coord n) := Metric.ball x 1
  let F := fun x => g x x
  have ho (x) : IsOpen (U x) := Metric.isOpen_ball
  have hx (x) : x ∈ U x := Metric.mem_ball_self one_pos
  have eq (x) : EqOn F (g x) (U x) := by
    intro y hy
    have hy' : g y =ᵐ[volume.restrict (U y ∩ U x)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (he y).symm
    have hx' : f =ᵐ[volume.restrict (U y ∩ U x)] g x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (he x)
    exact Measure.eqOn_open_of_ae_eq (hy'.trans hx') ((ho y).inter (ho x))
      (hg y).continuous.continuousOn (hg x).continuous.continuousOn ⟨hx y,hy⟩
  refine ⟨F,contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · exact (hg x).contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem ((ho x).mem_nhds (hx x)) (fun _ hy => eq x hy))
  obtain ⟨T,hT,hc⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  have hu : (⋃ x, U x) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,hx x⟩
  have hF : f =ᵐ[volume.restrict (⋃ x ∈ T, U x)] F := by
    refine (ae_eq_restrict_biUnion_iff U hT _ _).mpr (fun x _ => ?_)
    filter_upwards [ae_restrict_mem (ho x).measurableSet,he x] with y hy hy'
    exact hy'.trans (eq x hy).symm
  rwa [hc,hu,Measure.restrict_univ] at hF

/-- A real bump and its imaginary multiple recover both components of
the weighted function on the region where the bump is one. -/
theorem glue_weighted (hp : ContDiff ℝ ∞ φ)
    (h : ∀ χ : Coord n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ g : Coord n → ℝ, ContDiff ℝ ∞ g ∧
        (fun z => (f z * (weight φ z : ℂ) * conj (χ z)).re) =ᵐ[volume] g) :
    ∃ F : Coord n → ℂ, ContDiff ℝ ∞ F ∧ f =ᵐ[volume] F := by
  apply glue_patches
  intro x
  let b : ContDiffBump x := ⟨1,2,one_pos,by norm_num⟩
  let χ := fun z => (b z : ℂ)
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hc : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hb
  have hk : HasCompactSupport χ := b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  obtain ⟨u,hu,eu⟩ := h χ hc hk
  obtain ⟨v,hv,ev⟩ := h (fun z => Complex.I * χ z) (contDiff_const.mul hc)
    (show HasCompactSupport ((fun _ : Coord n => Complex.I) * χ) from hk.mul_left)
  let g := fun z => ((u z : ℂ) + (v z : ℂ) * Complex.I) / (weight φ z : ℂ)
  have hw : ContDiff ℝ ∞ (weight φ) := hp.neg.exp
  have hg : ContDiff ℝ ∞ g :=
    by
      have hi : ContDiff ℝ ∞ (fun z => (weight φ z)⁻¹) :=
        hw.inv (fun z => (weight_pos φ z).ne')
      have hs : ContDiff ℝ ∞ (fun z =>
          ((u z : ℂ) + (v z : ℂ) * Complex.I) * (((weight φ z)⁻¹ : ℝ) : ℂ)) :=
        ((Complex.ofRealCLM.contDiff.comp hu).add
          ((Complex.ofRealCLM.contDiff.comp hv).mul contDiff_const)).mul
            (Complex.ofRealCLM.contDiff.comp hi)
      simpa only [g,div_eq_mul_inv,Complex.ofReal_inv] using hs
  refine ⟨g,hg,?_⟩
  apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
  filter_upwards [eu,ev] with z hz hw' hm
  have he : χ z = 1 := by
    have he : b z = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hm)
    simp [χ,he]
  change (f z * (weight φ z : ℂ) * conj (χ z)).re = u z at hz
  change (f z * (weight φ z : ℂ) * conj (Complex.I * χ z)).re = v z at hw'
  rw [he,map_one,mul_one] at hz
  rw [he,mul_one,Complex.conj_I,mul_neg,Complex.neg_re,Complex.mul_I_re,neg_neg] at hw'
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (weight_pos φ z).ne')).mpr (by
    rw [← hz,← hw',Complex.re_add_im])

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
