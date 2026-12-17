import ComplexFiberBundle.Geometry.HodgeVariation.EquivariantSliceDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSlices
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothOrbitLevel
noncomputable section

open Complex LieAlgebra Set Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

open ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices

open Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}
  {A : ι → ℂ → Module.End ℂ L}



variable [T2Space X] [CompactSpace X] (M : HitchinConnection P D)


variable {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : FiniteSlices Y) (i : O.I)
    (d : Coord (O.d i) ≃ₗ[ℂ] SemiharmonicTangent M)
    (σ : Coord (O.d i) → E) (r : E →ₗ[ℂ] JointArray ι L)

/-- The finite group acts on the given complex slice. Compare the two
actual derivatives before quotienting by the infinitesimal orbit. -/
theorem fderiv_no_reflection (g : (O.chart i).Γ)
    (hσ : DifferentiableAt ℝ σ 0) (hd : SliceDifferential M d σ r)
    {a : E → E} (ha : DifferentiableAt ℝ a (σ 0))
    (he : σ ∘ (O.chart i).actionMap g =ᶠ[𝓝 0] a ∘ σ)
    (hA : MetricStabilizer P A)
    (hF : ∀ x, FrameChange j A (r (fderiv ℝ σ 0 x))
      (r (fderiv ℝ a (σ 0) (fderiv ℝ σ 0 x)))) :
    NoReflection (fderiv ℂ ((O.chart i).actionMap g) 0) := by
  have hfix : (O.chart i).actionMap g 0 = 0 :=
    ((O.chart i).actionMap_apply g (O.center i)).trans (congrArg Subtype.val (O.fix i g))
  have hc := reads_equivariant_germ M d σ r hσ hd
    ((O.chart i).analytic_actionMap g (O.center i)).differentiableAt hfix ha he hA hF
  exact (quotient_no_reflection M d (fderiv ℂ ((O.chart i).actionMap g) 0).toLinearMap ((O.chart i).periodic_derivative (O.center i) g
    (O.fix i g)) hA hc).2

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
end
