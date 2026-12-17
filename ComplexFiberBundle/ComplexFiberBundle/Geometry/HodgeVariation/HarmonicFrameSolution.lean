import ComplexFiberBundle.Geometry.HodgeVariation.HarmonicFrameProjection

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
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open Dirichlet.Evolution
variable [Nonempty X] (C : HitchinConnection P D) (K : Choices P)
    {m : BeltramiRep j} {a b : ι → ℂ → L}

/-- A covariantly anti-Hermitian derivative in the moving frames is
equivalent to the harmonic equation for the transported metric. -/
theorem harmonic_of_frame (h : admissible m 1) (hs : SolvesInFrames C K m a b) :
    IsHarmonic C m 1 h K := by
  let R := alter P K
  let p := component C K
  let u := Harmonic.rotated R p m 1 h
  intro i z hz
  obtain ⟨E,τ,q,B,B',he,⟨d,hd,hy⟩,_⟩ := hs i z hz
  let μ := fun w => higgsFactor * m.v i w
  let v := fun w => q w - conj (μ w) • τ w (q w)
  have h₁ : (u.val i) =ᶠ[𝓝 z] (fun w => E w (v w)) := by
    filter_upwards [(j.e i).open_target.eventually_mem hz,eventually_eventually_nhds.mpr he] with w hw hw'
    exact (projected_in_frame C K h hw hw').2.1
  have hc : p.val i z = E z (q z + conj (μ z) • τ z (q z)) :=
    (projected_in_frame C K h hz he).1
  have H := he.self_of_nhds
  let q₀ := q z + conj (μ z) • τ z (q z)
  let ξ := adjointPart P i z
  let e := E z d + (E z ⁅B' z + τ z q₀,v z⁆ - ⁅ξ,E z (v z)⁆)
  have h₂ : DbarAt (u.val i) z e := HiggsJets.bar_congr
    (bar_in_frame ξ H.bar (show DbarAt v z d from hd)) h₁
  have h₃ : e + ⁅connectionBar P R p i z,u.val i z⁆ = E z (d + ⁅B' z,v z⁆) := by
    change e + ⁅ξ - (alter P K).dag i z (p.val i z),u.val i z⁆ = _
    rw [h₁.self_of_nhds,hc,H.adj]
    dsimp only [e]
    rw [add_lie,map_add,H.lie (τ z q₀),sub_lie,map_add]
    dsimp only [q₀]
    abel
  apply closed_at_of_anti C K (v := u) hz h₂
  change R.dag i z (e + ⁅connectionBar P R p i z,u.val i z⁆) =
    -(e + ⁅connectionBar P R p i z,u.val i z⁆)
  rw [h₃]
  exact (H.adj _).trans ((congrArg (E z) hy).trans (map_neg (E z) _))

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
