import ComplexFiberBundle.Geometry.Energy.RotatedEnergySpeed
import ComplexFiberBundle.Geometry.Energy.HarmonicRotatedForm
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

def connectionZ (C : HitchinConnection P D) (a : Hol J) (i : ι) (z : ℂ) :=
  C.A i z + higgsPart P i z - a.val i z

/-- For β=Ψ∘j_t and u=−iβ^{1,0} in the original holomorphic frame,
β^{0,1}=−i u*. Thus d_A β=0 is ∂̄_A u + ∂_A(u*)=0. The coefficients
of A=D−Ψ are computed with no change to the underlying connection. -/
def Closed (C : HitchinConnection P D) (R : HiggsData J) (a u : Hol J) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∃ b c : L,
    DbarAt (u.val i) z b ∧ DzAt (fun w => R.dag i w (u.val i w)) z c ∧
    b + ⁅connectionBar P R a i z,u.val i z⁆ +
      (c + ⁅connectionZ C a i z,R.dag i z (u.val i z)⁆) = 0

theorem new_metric (C : HitchinConnection P D) {a : Hol J} (ha : SymmetricPart P R a)
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {f : ℂ → L} {c : L} (hf : DzAt f z c) :
    DbarAt (fun w => R.dag i w (f w)) z
      (R.dag i z (c + ⁅connectionZ C a i z,f z⁆) -
        ⁅connectionBar P R a i z,R.dag i z (f z)⁆) := by
  have hh : ChernAt P i f z (c + ⁅C.A i z,f z⁆) := by
    rw [(ofHitchin C).formula i z hz]
    simpa only [ofHitchin,add_sub_cancel_right] using hf
  let b := R.dag i z (a.val i z)
  let u := adjointPart P i z
  let Q := changeOp P R i z
  let T := (bracketLin L (b+b-u)).comp Q - Q.comp (bracketLin L u)
  have he := dbar_apply (f := changeOp P R i) (g := T)
    (y := fun w => P.dag i w (f w)) (ha i z hz) hh
  change DbarAt _ _ (Q (P.dag i z (c + ⁅C.A i z,f z⁆)) +
    (⁅b+b-u,Q (P.dag i z (f z))⁆ - Q ⁅u,P.dag i z (f z)⁆)) at he
  simp only [Q,b,u,adjointPart,change_apply,dag_square,dag_bracket P i z hz] at he
  convert he using 1
  simp only [connectionZ,connectionBar,adjointPart,map_add,map_sub,dag_bracket R i z hz,
    add_lie,sub_lie]
  rw [← lie_skew (R.dag i z (f z)) (R.dag i z (a.val i z)),
    ← lie_skew (R.dag i z (f z)) (R.dag i z (higgsPart P i z))]
  abel

theorem anti_derivative (C : HitchinConnection P D) {a u : Hol J}
    (ha : SymmetricPart P R a) (hu : Closed C R a u)
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) :
    ∃ b, DbarAt (u.val i) z b ∧
      R.dag i z (b + ⁅connectionBar P R a i z,u.val i z⁆) =
        -(b + ⁅connectionBar P R a i z,u.val i z⁆) := by
  obtain ⟨b,c,hb,hc,he⟩ := hu i z hz
  have h := new_metric C ha hz hc
  simp only [dag_square] at h
  have hk := dbarUnique P hb h
  have h' := eq_neg_of_add_eq_zero_right he
  rw [h'] at hk
  refine ⟨b,hb,?_⟩
  have hq := (eq_sub_iff_add_eq.mp hk)
  rw [map_neg] at hq
  simpa only [neg_neg] using (congrArg Neg.neg hq).symm

end Harmonic
end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
