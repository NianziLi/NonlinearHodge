import ComplexFiberBundle.Geometry.Energy.JacobiAdjointVelocity
import ComplexFiberBundle.Geometry.Energy.JacobiDolbeault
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

namespace Evolution

def doubleLinear (L : Type*) [LieRing L] [LieAlgebra ℂ L] : L →ₗ[ℂ] Module.End ℂ L :=
  ad ℂ L + ad ℂ L

theorem dbar_identity {u : ℂ → L} {z : ℂ} (h : Smooth u z)
    {f g : ℝ → L} (hb : DbarAt u z (g 0)) (hf : ∀ t, Velocity f (g t) t)
    (hg : ∀ t, Velocity g ⁅⁅f t,u z⁆,u z⁆ t) (x : L) (r : ℝ) :
    let Q := evolve (doubled (u z)) r
    DbarAt (fun w => evolve (doubled (u w)) r x) z
      (⁅acted (u z) f r,Q x⁆ - Q ⁅f 0,x⁆) := by
  obtain ⟨v,hv,hv'⟩ := solution_dbar_at (f := fun w => doubled (u w))
    (g := doubled (g 0)) (h.linear (doubleLinear L))
    (fun l => hb (l.comp (doubleLinear L))) x
  let Q := evolve (doubled (u z))
  let Z := fun t => ⁅acted (u z) f t,Q t x⁆ - Q t ⁅f 0,x⁆
  have he : v = Z := by
    apply unique_inhomogeneous (A := doubled (u z))
      (b := fun t => ⁅g 0 + g 0,Q t x⁆)
    · simp only [hv,Z,acted,Q,evolve_zero,add_sub_cancel_right,sub_self]
    · intro t
      rw [add_lie]
      exact (hv' t).2
    · exact fun t => differentiated hf hg x t
  exact (show DbarAt (fun w => evolve (doubled (u w)) r x) z (Z r) from
    he ▸ (hv' r).1)

def frame (s : Sec J) (i : ι) (z : ℂ) := evolve (ad ℂ L (s.val i z)) 1

def frameChange (s : Sec J) (i : ι) (z : ℂ) := evolve (doubled (s.val i z)) 1

def terminal (P : HiggsData J) (s : Sec J) (hs : Hermitian P s) (i : ι) (z : ℂ) :=
  frame s i z (P.dag i z (((ray P s hs).q 1).val i z))

/-- In a central holomorphic frame, changing a reduction by Q transports
the Hermitian component of the flat connection. Its (0,1) coefficient b
in the new reduction obeys ∂̄Q = ad(2b−q*) Q − Q ad(q*). -/
theorem gaugeDerivative (P : HiggsData J) (s : Sec J) (hs : Hermitian P s) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (x : L) :
    let a := adjointPart P i z
    let b := terminal P s hs i z
    let Q := frameChange s i z
    DbarAt (fun w => frameChange s i w x) z (⁅b+b-a,Q x⁆ - Q ⁅a,x⁆) := by
  let c := initialSpeed P s
  let f := fun r => P.dag i z ((position s (central P) c r).val i z)
  let g := fun r => P.dag i z ((speed s (central P) c r).val i z)
  have hb : DbarAt (s.val i) z (g 0) := by
    have hc := (chernSection P s).choose_spec i z hz
    unfold ChernAt at hc
    simp only [hs i] at hc
    have he : (speed s (central P) c 0).val i z = c.val i z :=
      congrArg Prod.snd (step_zero s (central P) c i z)
    unfold g
    rw [he]
    exact hc
  have hf (r : ℝ) : Velocity f (g r) r :=
    (position_speed s (central P) c i z r).anti (P.dag i z).toLinearMap
  have hg := adjoint_velocity P hs (central P) c i z hz
  have hd := dbar_identity (u := s.val i) (s.property.2.1 i z hz) hb hf hg x 1
  have he : f 0 = adjointPart P i z :=
    congrArg (P.dag i z) (congrArg Prod.fst (step_zero s (central P) c i z))
  dsimp only [acted] at hd
  rw [he] at hd
  exact hd

end Evolution
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
