import ComplexFiberBundle.Geometry.PeriodMaps.RegularHodgePullback
import ComplexFiberBundle.Geometry.PeriodMaps.KernelBaseChange

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold TensorProduct
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Submersion

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open MovingData LocalSheaf

variable {X Y S T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace T]

variable {E F D Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    {f : X → S} {h : Y → T} {e : Y → X} {g : T → S}
variable (q : PullSquare f h e g)
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ Z]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,Z) 1 Y]
variable [T2Space X] [T2Space Y] (hc : AnalyticCartesian F D Z f h e g)
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ,E) 1 S] [IsManifold 𝓘(ℂ,F) 1 T]
    (sf : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (df : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (pf : SmoothProjectiveCurves f)
    (sh : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
    (dh : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)
    (ph : SmoothProjectiveCurves h)

/-- Simultaneous analytic base change. The four equivalences identify
the sheaves of locally represented sections, and their pure tensor
rules use the given square. The two last identities express naturality
of the integral and holomorphic coefficient maps. -/
def HodgeChange : Prop :=
  let p := productsOfCurve pf
  let r := productsOfCurve ph
  letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  ∃ (I : ∀ t, lattice p (g t) ≃ₗ[ℤ] lattice r t)
    (P : ∀ t, AnalyticStalk F t ⊗[AnalyticStalk E (g t)] holomorphic E p (g t)
      ≃ₗ[AnalyticStalk F t] holomorphic F r t)
    (Q : ∀ t, AnalyticStalk F t ⊗[AnalyticStalk E (g t)] oxGerm E D hf (g t)
      ≃ₗ[AnalyticStalk F t] oxGerm F Z hh t)
    (L : ∀ t, AnalyticStalk F t ⊗[AnalyticStalk E (g t)] ↥(hodgeKernel E D hf p (g t))
      ≃ₗ[AnalyticStalk F t] ↥(hodgeKernel F Z hh r t)),
    Realizes integerReg (inverse g (ZReg p)) (ZReg r) I ∧
    Realizes (OReg F) (targetReg E F p hg) (HReg F r) P ∧
    Realizes (OReg F) (structurePullReg hf hg) (oxReg F Z hh) Q ∧
    Realizes (OReg F) (kernelPullReg hf hg p) (kerReg F Z hh r) L ∧
    (∀ t x, I t x = latticeGerm q p r t x) ∧
    (∀ t b x, P t (b ⊗ₜ[AnalyticStalk E (g t)] x) = b • flatGerm q p r hg t x) ∧
    (∀ t b x, Q t (b ⊗ₜ[AnalyticStalk E (g t)] x) = b • pullStructureGerm q hf hh he hg t x) ∧
    (∀ t b x, (L t (b ⊗ₜ[AnalyticStalk E (g t)] x)).val = b • flatGerm q p r hg t x.val) ∧
    (∀ t x, flatGerm q p r hg t (coefficient E p (g t) x) = coefficient F r t (I t x)) ∧
    (∀ t x, pullStructureGerm q hf hh he hg t (mapIntToOx E D hf p (g t) x) =
      mapIntToOx F Z hh r t (I t x)) ∧
    (∀ t x, pullStructureGerm q hf hh he hg t (analyticToOxLinear E D hf p (g t) x) =
      analyticToOxLinear F Z hh r t (flatGerm q p r hg t x))

include hc sf df sh dh in
theorem hodgeBundleBaseChange : HodgeChange q hf hh he hg pf ph := by
  let p := productsOfCurve pf
  let r := productsOfCurve ph
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  obtain ⟨i,hi⟩ := analyticCartesian_homeomorphism q hf hh he hc sf df sh dh ph
  let P := flatChange q p r hg i hi
  have hP := flatChange_tmul q p r hg i hi
  choose Q hQ using fun t => (structureBaseChange q hf hh he hg hc sf df pf sh dh ph t).exists
  choose L hL using fun t =>
    kernelBaseChange (analyticToOxLinear E D hf p (g t)) (analyticToOxLinear F Z hh r t)
      (hodgeStalk_split hf sf df pf (g t))
      (flatGermLinear q p r hg t) (pullStructureGerm q hf hh he hg t)
      (flatGerm_commutes q p r hg hf hh he t) (P t) (Q t) (hP t) (hQ t)
  refine ⟨integralChange q p r i hi,P,Q,L,integralChange_realizes q p r i hi,
    flatChange_realizes q p r hg i hi,structureChange_realizes q hf hh he hg Q hQ,
    kernelChange_realizes q hf hh he hg p r L hL,integralChange_apply q p r i hi,
    hP,hQ,hL,?_,?_,flatGerm_commutes q p r hg hf hh he⟩
  · intro t x
    rw [integralChange_apply]
    exact flatGerm_coefficient q p r hg t x
  · intro t x
    rw [integralChange_apply]
    exact integralGerm_commutes q p r hg hf hh he t x

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
