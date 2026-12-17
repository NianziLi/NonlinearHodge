import ComplexFiberBundle.Geometry.Energy.HarmonicReductionEquation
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
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace Dirichlet
open BeltramiEnergy Set

namespace Reduction
open Evolution
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
variable {R : HiggsData J}

namespace Harmonic
open MetricJet

def traceForm (u : Hol J) (s : Sec J) : ScalarOneForm j where
  coeff i z := kill (u.val i z) (s.val i z)
  off i z hz := by
    simp only [u.property.1 i z hz,kill,map_zero,LinearMap.zero_apply]
  smooth i z hz := by
    rw [show (fun w => kill (u.val i w) (s.val i w)) = _ from
      funext (fun w => killing_expansion (u.val i w) (s.val i w))]
    apply ContDiffAt.sum
    intro k _
    exact ((u.property.2.1 i z hz _).mul (s.property.2.1 i z hz _)).of_le (by simp)
  glue i k x hi hk := by
    rw [u.property.2.2 i k x hi hk,s.property.2.2 i k x hi hk,one_smul]
    change killingForm ℂ L (j.jac i k x • _) _ = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
      killing_transport (J.g i k x) (J.bracket i k x hi hk)]

private theorem trace_bar {f g : ℂ → L} {z : ℂ} {a b : L}
    (hf : DbarAt f z a) (hg : DbarAt g z b) :
    ScalarBar (fun w => kill (f w) (g w)) z (kill a (g z) + kill (f z) b) := by
  rw [show (fun w => kill (f w) (g w)) = _ from funext (fun w => killing_expansion (f w) (g w)),
    killing_expansion a _,killing_expansion (f z) b,← Finset.sum_add_distrib]
  apply ScalarBar.sum
  intro k
  simpa only [add_comm,mul_comm] using
    (hf ((Module.finBasis ℂ L).coord k)).mul (hg (LieModule.traceForm ℂ L L (Module.finBasis ℂ L k)))

theorem divergence (C : HitchinConnection P D) (hp : HasPair R)
    {a u : Hol J} (ha : SymmetricPart P R a) (hu : Closed C R a u)
    {s : Sec J} (hs : Hermitian R s)
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) {d : L} (hd : DbarAt (s.val i) z d) :
    (traceForm u s).divergence i z =
      (kill (u.val i z) (d + ⁅connectionBar P R a i z,s.val i z⁆)).re := by
  obtain ⟨b,hb,he⟩ := anti_derivative C ha hu hz
  let A := connectionBar P R a i z
  let x := u.val i z
  let y := s.val i z
  have he' : (kill (b + ⁅A,x⁆) y).re = 0 := by
    have hh := real_kill hp hz (b + ⁅A,x⁆) y
    rw [he,hs i z,kill,kill,map_neg,LinearMap.neg_apply] at hh
    have hr := congrArg Complex.re hh
    rw [neg_re,conj_re] at hr
    unfold kill
    linarith
  have hi : kill ⁅A,x⁆ y + kill x ⁅A,y⁆ = 0 := by
    rw [← hp,← hp]
    exact R.reduction.adInvariant _ _ _
  have hu' : dbar (fun w => kill (u.val i w) (s.val i w)) z =
      kill b y + kill x d := by
    obtain ⟨T,hT,ht⟩ := trace_bar hb hd
    unfold dbar
    rw [hT.fderiv,ht,smul_eq_mul,smul_eq_mul,← mul_assoc,Complex.I_mul_I]
    ring
  change (dbar (fun w => kill (u.val i w) (s.val i w)) z).re = (kill x (d + ⁅A,y⁆)).re
  rw [hu',show kill b y + kill x d = kill (b+⁅A,x⁆) y + kill x (d+⁅A,y⁆) from by
    simp only [kill,map_add,LinearMap.add_apply]
    unfold kill at hi
    rw [add_add_add_comm,hi,add_zero],
    add_re,he',zero_add]

end Harmonic
end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
