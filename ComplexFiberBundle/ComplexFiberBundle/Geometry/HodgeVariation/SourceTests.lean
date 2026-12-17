import ComplexFiberBundle.Geometry.HodgeVariation.SourceDensity
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeWeakTests

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


def sourceTest (η : MixedForm J) (i : ι) (w : L) (φ : ℂ → ℂ)
    (b : Bar J) (p : Hol J) (z : ℂ) : ℂ :=
  gaugeTestValue P i w φ b p z + P.reduction.pair w (η.val i z) * φ z

theorem sourceTest_off (η : MixedForm J) (i : ι) (w : L) (φ : ℂ → ℂ)
    (b : Bar J) (p : Hol J) {z : ℂ} (hz : z ∉ tsupport φ) :
    sourceTest P η i w φ b p z = 0 := by
  rw [sourceTest,gaugeTestValue_off P i w φ b p hz,image_eq_zero_of_notMem_tsupport hz,
    mul_zero,add_zero]

theorem sourceTest_I (η : MixedForm J) (i : ι) (w : L) (φ : ℂ → ℂ) (b : Bar J) (p : Hol J)
    (hφ : ContDiff ℝ ∞ φ) :
    sourceTest P η i w (fun z => I * φ z) b p =
      fun z => I * sourceTest P η i w φ b p z := by
  funext z
  rw [sourceTest,sourceTest,gaugeTestValue_I P i w φ b p hφ]
  ring

variable [T2Space X] [CompactSpace X]

theorem source_test_pair (η : MixedForm J) (i : ι) (w : L) (φ : ℂ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ (j.e i).target) :
    ∃ t : Sec J, ∀ (b : Bar J) (p : Hol J),
      gaugePair P (gaugeD P t) (b,p) + sourceTerm P η t =
        (∫ z, sourceTest P η i w φ b p z).re := by
  obtain ⟨t,ht₁,ht₂⟩ := test_section J i w φ hφ hs ht
  refine ⟨t,fun b p => ?_⟩
  let F := sourceTest P η i w φ b p
  let f := fun k z => (P.reduction.pair (t.val k z) (η.val k z)).re
  let d := gaugeDensity P (gaugeD P t) (b,p) + f
  have hD : IsDensity j d := (gauge_isDensity P _ _).add (source_isDensity P η t)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ (j.e i).target
    · have h₁ := gaugeMetric_cont P i z hz (gaugeD P t).1 b
      have h₂ := gaugeMetric_cont P i z hz (gaugeD P t).2 p
      have h₃ := (η.property.2.1 i z hz (P.reduction.pair w)).continuousAt
      apply ((h₁.add h₂).add (h₃.mul hφ.continuous.continuousAt)).congr_of_eventuallyEq
      filter_upwards [(j.e i).open_target.eventually_mem hz] with y hy
      exact congrArg (· + _) (gaugeTestValue_chart P i w φ b p hφ ht₁ y hy)
    · have hn : z ∉ tsupport φ := fun h => hz (ht h)
      apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.eventually_mem hn] with y hy
      exact sourceTest_off P η i w φ b p hy
  have hFc : HasCompactSupport F := by
    apply hs.mono'
    intro z hz
    by_contra hn
    exact hz (sourceTest_off P η i w φ b p hn)
  have hi : Integrable F := hF.integrable_of_hasCompactSupport hFc
  have hoff : ∀ k z, z ∈ (j.e k).target →
      (j.e k).symm z ∉ (j.e i).symm '' tsupport φ → d k z = 0 := by
    intro k z hz hn
    have hv := ht₂ k z hz hn
    simp only [d,Pi.add_apply,gaugeDensity_off P b p k z hz hv,f,hv.self_of_nhds,
      map_zero,LinearMap.zero_apply,Complex.zero_re,zero_add]
  calc
    _ = chartIntegral j d := (chartIntegral_add (gauge_isDensity P _ _)
      (source_isDensity P η t)).symm
    _ = ∫ z in tsupport φ, d i z := chartIntegral_eq_setIntegral hD i hs ht hoff
    _ = ∫ z in tsupport φ, (F z).re := by
      apply setIntegral_congr_fun hs.measurableSet
      intro z hz
      simp only [d,Pi.add_apply,F,sourceTest,Complex.add_re,
        gaugeTestValue_chart P i w φ b p hφ ht₁ z (ht hz),f,ht₁ z (ht hz),map_smul,
        LinearMap.smul_apply,smul_eq_mul,mul_comm (φ z)]
      rfl
    _ = ∫ z, (F z).re := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have h : F z = 0 := sourceTest_off P η i w φ b p hz
      rw [h,Complex.zero_re]
    _ = _ := integral_re hi

theorem source_test_complex (η : MixedForm J) (s : ℕ → Sec J)
    (h : ∀ t : Sec J, Tendsto (fun n => gaugePair P (gaugeD P t) (gaugeD P (s n)) +
      sourceTerm P η t) atTop (𝓝 0))
    (i : ι) (w : L) (φ : ℂ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ (j.e i).target) :
    Tendsto (fun n => ∫ z, sourceTest P η i w φ
      (gaugeD P (s n)).1 (gaugeD P (s n)).2 z) atTop (𝓝 0) := by
  obtain ⟨t,ht₁⟩ := source_test_pair P η i w φ hφ hs ht
  let ψ := fun z => I * φ z
  have he : tsupport ψ ⊆ tsupport φ := by
    apply closure_mono
    intro z hz h
    exact hz (by simp [ψ,h])
  have hc : HasCompactSupport ψ := hs.of_isClosed_subset (isClosed_tsupport _) he
  obtain ⟨u,ht₂⟩ := source_test_pair P η i w ψ (contDiff_const.mul hφ) hc (he.trans ht)
  have href := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (h t)
  have him := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (h u)
  have hlim := href.sub (him.mul_const I)
  simp only [Function.comp_def,Complex.ofReal_zero,zero_mul,sub_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have e (a : ℂ) : (a.re : ℂ) - ((I * a).re : ℂ) * I = a := by
    apply Complex.ext <;> simp
  let b := (gaugeD P (s n)).1
  let p := (gaugeD P (s n)).2
  rw [ht₁ b p,ht₂ b p]
  unfold ψ
  rw [sourceTest_I P η i w φ b p hφ,integral_const_mul]
  exact e _

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end