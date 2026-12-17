import ComplexFiberBundle.Geometry.HodgeVariation.MixedFrameRates
import ComplexFiberBundle.Geometry.HodgeVariation.MovingChernEquation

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

open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
variable {κ : Type*} {j' : CurveAtlas X κ}
    {J' : AdjointFrames j' L} {P' : HiggsData J'} {D' : PrincipalJet J'}
    (C : HitchinConnection P D) (C' : HitchinConnection P' D')
/-- Pull the moving holomorphic-frame equations to the reference
coordinate. The same frame identifies both local coefficients. -/
theorem solves_of_mixed_rates (m : BeltramiRep j) (a b : ι → ℂ → L)
    (hr : MovingRead P' m a b)
    (K : Choices (oppositeData P)) (E : ι → κ → X → L ≃ₗ[ℂ] L)
    (hσ : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z)
    (hl : ∀ i k x v w, E i k x ⁅v,w⁆ = ⁅E i k x v,E i k x w⁆)
    (ht : ∀ i k x, x ∈ (j.e i).source → x ∈ (j'.e k).source → ∀ v,
      (alter (oppositeData P) K).dag i (j.e i x) (E i k x v) =
        E i k x (P'.dag k (j'.e k x) v))
    (hd : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      MixedRates C C' i k (fun w => j'.e k ((j.e i).symm w))
        (fun w => E i k ((j.e i).symm w)) z) :
    SolvesInFrames (oppositeConnection C) K m (-a) (-b) := by
  intro i z hz
  obtain ⟨k,hk,r,hb,ha,R,hL,he,hf⟩ := hr i z hz
  let ζ := fun w => j'.e k ((j.e i).symm w)
  let μ := fun w => higgsFactor * m.v i w
  let T := fun w => E i k ((j.e i).symm w)
  let τ := fun w x => P'.dag k (ζ w) x
  let q := fun w => r w • (-higgsPart P' k (ζ w))
  refine ⟨T,τ,q,fun w => r w • C'.A k (ζ w),fun w => (μ w * r w) • C'.A k (ζ w),
    ?_,?_,R,hL,?_⟩
  · have hu : ∀ᶠ w in 𝓝 z, (j.e i).symm w ∈ (j'.e k).source :=
      ((j.e i).symm.continuousAt hz).eventually ((j'.e k).open_source.eventually_mem hk)
    filter_upwards [(j.e i).open_target.eventually_mem hz,hu,ha,hb] with w hw hw' h₁ h₂
    have hT (x : L) : (alter (oppositeData P) K).dag i w (T w x) = T w (P'.dag k (ζ w) x) := by
      have p := ht i k _ ((j.e i).map_target hw) hw' x
      rw [(j.e i).right_inv hw] at p
      exact p
    exact frame_of_rates C C' K (a := r) (μ := μ) (ζ := ζ) (E := T)
      (hd i k w hw hw') (hl i k _) hT h₂ h₁
      (moving_metric C' (ζ := ζ) (i := k) (a := r w) (b := μ w * r w)
        ((j'.e k).map_source hw') h₂ h₁)
  · exact moving_higgs C' (ζ := ζ) (i := k) (a := r) (μ := μ)
      ((j'.e k).map_source hk) (hσ i k z hz hk) hb ha
  · have hx : higgsFactor⁻¹ • q z = -(r z • P'.H.a k (ζ z)) := by
      change higgsFactor⁻¹ • r z • -(higgsFactor • P'.H.a k (ζ z)) = _
      rw [smul_neg,smul_neg,smul_comm,inv_smul_smul₀ (by simp [higgsFactor])]
    rw [hx]
    change -a i z = _ ∧ -b i z = R (P'.dag k (ζ z) _)
    rw [he,hf,map_neg,map_neg,map_neg]
    exact ⟨rfl,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
