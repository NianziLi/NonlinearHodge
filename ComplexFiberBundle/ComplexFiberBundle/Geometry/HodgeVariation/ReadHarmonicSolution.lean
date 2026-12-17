import ComplexFiberBundle.Geometry.HodgeVariation.HarmonicFrameSolution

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

open HiggsJets
variable [ConnectedSpace X]
    {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n}
    {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}

/-- Read both coefficients in the same frame after passing to the
physical coframe of the marked surface. -/
theorem read_solution_of_frame (F : Family M j) (c : ∀ w, HitchinConnection (Pw w) (Dw w))
    {a b : M × W → ι → ℂ → L} (v : M × W)
    (h : admissible (F.m v.1) 1)
    (hK : ∃ K, SolvesInFrames (c v.2) K (F.m v.1) (a v) (b v)) :
    ReadsSolution F c a b v := by
  obtain ⟨K,hs⟩ := hK
  refine ⟨h,K,harmonic_of_frame (c v.2) K h hs,?_⟩
  intro p i z hz
  obtain ⟨E,τ,q,B,B',he,_,R,hr,ha,hb⟩ := hs i z hz
  have H := he.self_of_nhds
  have hl (x y : L) : (E z).symm ⁅x,y⁆ = ⁅(E z).symm x,(E z).symm y⁆ := by
    apply (E z).injective
    rw [H.lie,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  have hf : (field F (c v.2) p).val i z = E z (higgsFactor⁻¹ • q z) := by
    let s := component (c v.2) K
    let b := beltrami F v.1
    have hm : b.v i z = higgsFactor * (F.m v.1).v i z := by
      change ((1 : ℝ) : ℂ) * higgsFactor * (F.m v.1).v i z = _
      rw [ofReal_one,one_mul]
    change higgsFactor⁻¹ • (det (b.v i z) : ℂ)⁻¹ •
      (s.val i z - conj (b.v i z) • (alter (Pw v.2) K).dag i z (s.val i z)) = _
    rw [hm]
    exact (projected_in_frame (c v.2) K h hz he).2.2
  refine ⟨(E z).symm.trans R,?_,?_,?_⟩
  · intro x y
    simp only [LinearEquiv.trans_apply,hl,hr]
  · rw [hf,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact ha
  · rw [hf,H.adj,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact hb

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
