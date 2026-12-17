import ComplexFiberBundle.Geometry.Energy.RelativeReductionFrame
import ComplexFiberBundle.Geometry.Energy.SmoothCompactReductionLog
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

def transform (s : Sec J) (a : Hol J) : Hol J := by
  refine ⟨fun i z => frame s i z (a.val i z),?_,?_,?_⟩
  · intro i z hz
    simp only [a.property.1 i z hz,map_zero]
  · intro i z hz
    have hs : Smooth (s.val i) z := s.property.2.1 i z hz
    have ha : Smooth (a.val i) z := a.property.2.1 i z hz
    exact smooth_solve (hs.linear (bracketLin L)) ha (contDiffAt_const (c := (1:ℝ)))
  · intro i k x hi hk
    let g := j.jac i k x • (J.g i k x).toLinearMap
    have he (y : L) : g (ad ℂ L (s.val k (j.e k x)) y) =
        ad ℂ L (s.val i (j.e i x)) (g y) := by
      rw [s.property.2.2 i k x hi hk,one_smul]
      change j.jac i k x • J.g i k x ⁅s.val k (j.e k x),y⁆ = ⁅_,j.jac i k x • J.g i k x y⁆
      rw [J.bracket i k x hi hk,lie_smul]
    dsimp only
    rw [a.property.2.2 i k x hi hk]
    exact (natural g he (a.val k (j.e k x)) 1).symm

theorem transform_val (s : Sec J) (a : Hol J) (i : ι) (z : ℂ) :
    (transform s a).val i z = frame s i z (a.val i z) := rfl

theorem transform_real (s : Sec J) (hs : Hermitian P s) {i : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) (hq : Evolution.frameChange s i z = changeOp P R i z)
    (a : Hol J) (v : ℂ) :
    realForm R (transform s a) i z v = frame s i z (realForm P a i z v) := by
  simp only [realForm,transform_val,dag_frame s hs hz hq,splitCoeff,map_add,map_smul]

theorem transformed_energy (s : Sec J) (hs : Hermitian P s)
    (hq : ∀ i z, z ∈ (j.e i).target → Evolution.frameChange s i z = changeOp P R i z)
    (a : Hol J) (M : Partition j) (m : BeltramiRep j) (t : ℝ) :
    energy R M m (transform s a) t = energy P M m a t := by
  apply M.congr_density
  intro i z hz
  have hw (f g : ℂ → L) : wedgeDensity f g = -2 * (dot (f 1) (g I) - dot (f I) (g 1)) := by
    simp [wedgeDensity,dot,mul_re]
  simp only [density,hw,transform_real s hs hz (hq i z hz),dot_frame]

end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
