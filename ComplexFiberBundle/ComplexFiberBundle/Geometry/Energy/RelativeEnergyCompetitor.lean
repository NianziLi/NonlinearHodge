import ComplexFiberBundle.Geometry.Energy.RelativeJacobiInequality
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

variable {S : HiggsData J}

def connectionBar (P R : HiggsData J) (a : Hol J) (i : ι) (z : ℂ) :=
  adjointPart P i z - R.dag i z (a.val i z)

theorem competitor [IsKilling ℂ L] (hp : HasPair R)
    {fr fs : Hol J} (hr : SymmetricPart P R fr) (hs : SymmetricPart P S fs)
    {s : Sec J} (her : Hermitian R s)
    (hq : ∀ i z, z ∈ (j.e i).target → Evolution.frameChange s i z = changeOp R S i z)
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) {d : L} (hd : DbarAt (s.val i) z d)
    (v : ℂ) :
    let y := realForm R fr i z v
    let x := realForm S fs i z v
    let c := d + ⁅connectionBar P R fr i z,s.val i z⁆
    dot y y + 2 * dot y (realBar R i z c v) ≤ dot x x := by
  let b := R.dag i z (fr.val i z)
  let c := d + ⁅connectionBar P R fr i z,s.val i z⁆
  let F := solve (jac (s.val i z)) (b,c)
  let f := fun t => (F t).1
  let g := fun t => (F t).2
  have hf (t : ℝ) : Velocity f (g t) t := by
    have h := velocity (jac (s.val i z)) (b,c) t
    rw [jac_apply] at h
    exact h.linear (LinearMap.fst ℂ L L)
  have hg (t : ℝ) : Velocity g ⁅⁅f t,s.val i z⁆,s.val i z⁆ t := by
    have h := velocity (jac (s.val i z)) (b,c) t
    rw [jac_apply] at h
    exact h.linear (LinearMap.snd ℂ L L)
  have hf₀ : f 0 = b := congrArg Prod.fst (initial _ _)
  have hg₀ : g 0 = c := congrArg Prod.snd (initial _ _)
  have hb : frame s i z (f 1) = S.dag i z (fs.val i z) := by
    apply corrected hr hs hz
    intro x
    have h := shifted_dbar (u := s.val i) (a := adjointPart P i z) (s.property.2.1 i z hz)
      hd hf₀ hg₀ hf hg x 1
    change DbarAt (fun w => Evolution.frameChange s i w x) z
      (⁅frame s i z (f 1) + frame s i z (f 1) - adjointPart P i z,
        Evolution.frameChange s i z x⁆ -
        Evolution.frameChange s i z ⁅b+b-adjointPart P i z,x⁆) at h
    rw [hq i z hz] at h
    have he : (fun w => Evolution.frameChange s i w x) =ᶠ[𝓝 z] fun w => changeOp R S i w x := by
      filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
      rw [hq i w hw]
    intro l
    obtain ⟨T,hT,heq⟩ := h l
    exact ⟨T,hT.congr_of_eventuallyEq (he.symm.fun_comp l),heq⟩
  have he : realForm S fs i z v = frame s i z (realBar R i z (f 1) v) := by
    have ht : fs.val i z = frame s i z (R.dag i z (f 1)) := by
      rw [← dag_frame s her hz (hq i z hz),hb,dag_square]
    rw [realForm,splitCoeff,← hb,ht,realBar,splitCoeff,conj_conj,map_add,map_smul,map_smul,add_comm]
  dsimp only
  rw [he,dot_frame]
  have hk := field_endpoint hp hz (her i z) hf hg v
  simp only [hf₀,hg₀,b,realBar_adjoint] at hk
  exact hk

end Harmonic
end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
