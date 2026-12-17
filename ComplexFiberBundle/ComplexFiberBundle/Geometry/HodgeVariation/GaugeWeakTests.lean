import ComplexFiberBundle.Geometry.HodgeVariation.GaugeTestValue
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeDensity
import ComplexFiberBundle.Geometry.HodgeVariation.CurveDensityLocal

noncomputable section
open Set Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J}

open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open MeasureTheory

variable [T2Space X] [CompactSpace X] (P : HiggsData J)

/-- Testing the global real pairing with a section supported inside a
single coordinate chart gives the real part of the complex test integral. -/
theorem gauge_test_pair (i : ι) (w : L) (φ : ℂ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ (j.e i).target) :
    ∃ t : Sec J, ∀ (b : Bar J) (p : Hol J),
      Integrable (gaugeTestValue P i w φ b p) ∧
      gaugePair P (gaugeD P t) (b,p) = (∫ z, gaugeTestValue P i w φ b p z).re := by
  obtain ⟨t,ht₁,ht₂⟩ := test_section J i w φ hφ hs ht
  refine ⟨t,fun b p => ?_⟩
  let F := gaugeTestValue P i w φ b p
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ (j.e i).target
    · have h₁ := gaugeMetric_cont P i z hz (gaugeD P t).1 b
      have h₂ := gaugeMetric_cont P i z hz (gaugeD P t).2 p
      apply (h₁.add h₂).congr_of_eventuallyEq
      filter_upwards [(j.e i).open_target.eventually_mem hz] with y hy
      exact gaugeTestValue_chart P i w φ b p hφ ht₁ y hy
    · have hn : z ∉ tsupport φ := fun h => hz (ht h)
      apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.eventually_mem hn] with y hy
      exact gaugeTestValue_off P i w φ b p hy
  have hFc : HasCompactSupport F := by
    apply hs.mono'
    intro z hz
    by_contra hn
    exact hz (gaugeTestValue_off P i w φ b p hn)
  have hi : Integrable F := hF.integrable_of_hasCompactSupport hFc
  refine ⟨hi,?_⟩
  have hoff : ∀ k z, z ∈ (j.e k).target →
      (j.e k).symm z ∉ (j.e i).symm '' tsupport φ → gaugeDensity P (gaugeD P t) (b,p) k z = 0 :=
    fun k z hz hn => gaugeDensity_off P b p k z hz (ht₂ k z hz hn)
  calc
    _ = ∫ z in tsupport φ, gaugeDensity P (gaugeD P t) (b,p) i z :=
      chartIntegral_eq_setIntegral (gauge_isDensity P _ _) i hs ht hoff
    _ = ∫ z in tsupport φ, (F z).re := by
      apply setIntegral_congr_fun hs.measurableSet
      intro z hz
      exact congrArg Complex.re (gaugeTestValue_chart P i w φ b p hφ ht₁ z (ht hz)).symm
    _ = ∫ z, (F z).re := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have h : F z = 0 := gaugeTestValue_off P i w φ b p hz
      rw [h,Complex.zero_re]
    _ = _ := integral_re hi

/-- Orthogonality in the limit for every fixed gauge direction yields
the full complex weak equation, by also testing with i times the test. -/
theorem gauge_test_complex (b : ℕ → Bar J) (p : ℕ → Hol J)
    (h : ∀ t : Sec J, Tendsto (fun n => gaugePair P (gaugeD P t) (b n,p n)) atTop (𝓝 0))
    (i : ι) (w : L) (φ : ℂ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ (j.e i).target) :
    Tendsto (fun n => ∫ z, gaugeTestValue P i w φ (b n) (p n) z) atTop (𝓝 0) := by
  obtain ⟨t,ht₁⟩ := gauge_test_pair P i w φ hφ hs ht
  let ψ := fun z => I * φ z
  have he : tsupport ψ ⊆ tsupport φ := by
    apply closure_mono
    intro z hz h
    exact hz (by simp [ψ,h])
  have hc : HasCompactSupport ψ := hs.of_isClosed_subset (isClosed_tsupport _) he
  obtain ⟨s,ht₂⟩ := gauge_test_pair P i w ψ (contDiff_const.mul hφ) hc (he.trans ht)
  have href := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (h t)
  have him := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (h s)
  have hlim := href.sub (him.mul_const I)
  simp only [Function.comp_def,Complex.ofReal_zero,zero_mul,sub_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  rw [(ht₁ (b n) (p n)).2,(ht₂ (b n) (p n)).2]
  unfold ψ
  rw [gaugeTestValue_I P i w φ (b n) (p n) hφ,integral_const_mul]
  have e (a : ℂ) : (a.re : ℂ) - ((I * a).re : ℂ) * I = a := by
    apply Complex.ext <;> simp
  exact e _

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
