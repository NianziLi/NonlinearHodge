import ComplexFiberBundle.Geometry.HodgeVariation.GaugeDifferential
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}


open private commute_chern from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

/-- The holomorphic infinitesimal centralizer of a Higgs field is
parallel for a solution of Hitchin's equation and centralizes the
adjoint Higgs field. -/
theorem gauge_parallel [CompactSpace X] [T2Space X]
    (M : HitchinConnection P D) (s : Sec J) (hs : gaugeD P s = 0)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ChernAt P i (s.val i) z 0 ∧ ⁅adjointPart P i z,s.val i z⁆ = 0 := by
  have hbar (a : ι) (w : ℂ) (hw : w ∈ (j.e a).target) :
      DbarAt (s.val a) w ((0 : Bar J).val a w) := by
    have h := gaugeD_bar P s a w hw
    rw [hs] at h
    exact h
  have hq (a : ι) (w : ℂ) : ⁅higgsPart P a w,s.val a w⁆ = 0 := by
    rw [← gaugeD_bracket P s a w,hs]
    rfl
  obtain ⟨p,hp⟩ := chernSection P s
  have he := energy P (adjSec P s) p (fun a w => P.dag a w (p.val a w)) (by
    intro a w hw
    refine ⟨hp a w hw,(dag_square P a w _).symm,?_⟩
    obtain ⟨d,hd,hr⟩ := commute_chern M s p hp 0 hbar a w hw
    change DbarAt (fun y => P.dag a y 0) w (P.dag a w d) at hd
    simp only [map_zero] at hd
    have hd₀ := dbarUnique P hd (DbarAt.zero w)
    have hd' : d = 0 := by
      rw [← dag_square P a w d,hd₀,map_zero]
    rw [hd',add_zero,lie_lie,hq,lie_zero,sub_zero] at hr
    change DbarAt _ _ (-⁅higgsPart P a w,P.dag a w ⁅higgsPart P a w,P.dag a w (s.val a w)⁆⁆)
    rw [dag_bracket P a w hw,dag_square,← lie_neg,lie_skew _ (s.val a w)]
    exact hr)
  obtain ⟨h₁,h₂⟩ := he i z hz
  constructor
  · have hp₀ : p.val i z = 0 := by rw [← dag_square P i z (p.val i z),h₁,map_zero]
    rw [← hp₀]
    exact hp i z hz
  · change ⁅higgsPart P i z,P.dag i z (s.val i z)⁆ = 0 at h₂
    have hh := congrArg (P.dag i z) h₂
    rw [dag_bracket P i z hz,dag_square,map_zero] at hh
    rw [adjointPart,← lie_skew _ (s.val i z),hh,neg_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end