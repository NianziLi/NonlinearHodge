import ComplexFiberBundle.Geometry.Energy.EnergyMixedOnFamilies
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] 
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Mixed
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

theorem horizontalMixedDerivative (ξ : RealTangent j) (H : FixedPair Q)
    (s : Variation H E) (q : M → SolutionClass Q) (x : M)
    (hq : ∀ᶠ y in 𝓝 x,
       q y = s.point (extChartAt 𝓘(ℝ, E) x y - extChartAt 𝓘(ℝ, E) x x)) :
    (∃! d, MixedDerivative ξ H d) ∧
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => horizontal10 ξ (q y)) x
      ((2:ℂ) • s.covector ξ) ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (∃ c : ℝ → M, c 0 = x ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight (v : E)) ∧
        q ∘ c =ᶠ[𝓝 0] familyPoint (s.ray v)) ∧
      QuadraticInvariant.Velocity (s.ray v) (s.tangent v) ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => horizontal10 ξ (q y)) x v =
        mixedDifferential ξ H (s.tangent v) ∧
      mixedDifferential ξ H (s.tangent v) =
        (2:ℂ) * omegaB H (thetaClass H ξ) (s.tangent v) ∧
      HasDerivAt (fun t => realSlope ξ (familyPoint (s.ray v) t))
        (2 * (functional ξ (mixed H (s.tangent v))).re) 0 := by
  obtain ⟨h1,h2,_⟩ := Variation.hamiltonianAt.{_,_,_,_,_,_,_,0} s ξ q x hq
  let D : ℂ →L[ℝ] ℂ := (2:ℂ) • ContinuousLinearMap.id ℝ ℂ
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => horizontal10 ξ (q y)) x
      ((2:ℂ) • s.covector ξ) := by
    have h4 := D.hasFDerivAt.hasMFDerivAt.comp x h1
    exact h4.congr_of_eventuallyEq (Eventually.of_forall fun y => horizontal10_eq ξ (q y))
  refine ⟨mixed_unique ξ H,h3,?_⟩
  intro v
  obtain ⟨hc,hv,hd⟩ := h2 v
  refine ⟨hc,hv,?_,rfl,(mixed_along ξ H _ _ hv).2⟩
  rw [h1.mfderiv] at hd
  rw [h3.mfderiv]
  exact congrArg (fun z : ℂ => 2 * z) hd

end Mixed

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
