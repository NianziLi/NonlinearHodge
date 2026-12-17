import ComplexFiberBundle.Geometry.Energy.JacobiTransport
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

def doubled (s : L) := ad ℂ L s + ad ℂ L s

omit [FiniteDimensional ℂ L] in
theorem doubled_apply (s x : L) : doubled s x = ⁅s,x⁆ + ⁅s,x⁆ := rfl

omit [FiniteDimensional ℂ L] in
theorem doubled_lie (s x y : L) :
    doubled s ⁅x,y⁆ = ⁅doubled s x,y⁆ + ⁅x,doubled s y⁆ := by
  simp only [doubled_apply,lie_lie,add_lie,lie_add]
  abel

def acted (s : L) (f : ℝ → L) (t : ℝ) :=
  evolve (ad ℂ L s) t (f t) + evolve (ad ℂ L s) t (f t) - f 0

theorem acted_derivative {f g : ℝ → L} {s : L}
    (hf : ∀ t, Velocity f (g t) t)
    (hg : ∀ t, Velocity g ⁅⁅f t,s⁆,s⁆ t) (t : ℝ) :
    Velocity (acted s f) (doubled s (acted s f t) + (g 0 + g 0)) t := by
  apply first_order (A := ad ℂ L s) hf
  intro u
  apply (hg u).eq
  change _ = ⁅s,⁅s,f u⁆⁆
  rw [← lie_skew ⁅f u,s⁆ s,← lie_skew (f u) s,lie_neg,neg_neg]

theorem differentiated {f g : ℝ → L} {s : L}
    (hf : ∀ t, Velocity f (g t) t)
    (hg : ∀ t, Velocity g ⁅⁅f t,s⁆,s⁆ t) (x : L) (t : ℝ) :
    let Q := evolve (doubled s)
    let Z := fun r => ⁅acted s f r,Q r x⁆ - Q r ⁅f 0,x⁆
    Velocity Z (doubled s (Z t) + ⁅g 0 + g 0,Q t x⁆) t := by
  have h (v : L) : Velocity (fun r => evolve (doubled s) r v)
      (doubled s (evolve (doubled s) t v)) t := velocity _ _ _
  exact (((acted_derivative hf hg t).lie (h x)).sub (h ⁅f 0,x⁆)).eq
    (by rw [map_sub,doubled_lie,add_lie]; abel)

theorem adjoint_velocity (P : HiggsData J) {s : Sec J} (hs : Hermitian P s)
    (a c : Hol J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (t : ℝ) :
    Velocity (fun r => P.dag i z ((speed s a c r).val i z))
      ⁅⁅P.dag i z ((position s a c t).val i z),s.val i z⁆,s.val i z⁆ t := by
  refine ((acceleration s a c i z t).anti (P.dag i z).toLinearMap).eq ?_
  change P.dag i z ⁅⁅_,_⁆,_⁆ = _
  rw [dag_bracket P i z hz,dag_bracket P i z hz,hs i z,← lie_skew (s.val i z),
      ← lie_skew (s.val i z),neg_lie,neg_neg]

end Evolution
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
