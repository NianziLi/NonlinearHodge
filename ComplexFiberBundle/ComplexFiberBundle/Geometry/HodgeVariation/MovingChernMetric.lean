import ComplexFiberBundle.Geometry.HodgeVariation.MovingCoordinateChain
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicMetricBounds
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private exists_bar from
  ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

/-- The adjoint interchanges the two Chern derivatives in a holomorphic frame. -/
theorem dual_ordinary (C : HitchinConnection P D) {i : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) {f : ℂ → L} (hf : DbarAt f z 0) :
    DzAt (fun w => P.dag i w (f w)) z (-⁅C.A i z,P.dag i z (f z)⁆) := by
  have h : ChernAt P i (fun w => P.dag i w (f w)) z 0 := by
    simpa only [ChernAt,dag_square,map_zero] using hf
  simpa only [zero_sub] using (chern_in_frame C i z hz _ _).mp h

theorem moving_metric (C : HitchinConnection P D) {i : ι} {ζ : ℂ → ℂ}
    {z a b : ℂ} (hz : ζ z ∈ (j.e i).target)
    (hb : ScalarBar ζ z b) (ha : ScalarBar (fun w => conj (ζ w)) z (conj a))
    (x : L) : DbarAt (fun w => P.dag i (ζ w) x) z
      (P.dag i (ζ z) ⁅a • C.A i (ζ z),x⁆ - ⁅b • C.A i (ζ z),P.dag i (ζ z) x⁆) := by
  have hx : DbarAt (fun _ => x) (ζ z) 0 := by
    intro l
    rw [map_zero]
    exact ScalarBar.fixed _ _
  have h := moving_chain hb ha (dual_ordinary C hz hx) (C.metric i _ hz x)
  rw [smul_lie,smul_lie,map_smulₛₗ,sub_eq_add_neg,add_comm]
  simpa only [smul_neg] using h

theorem negative_readout (C : HitchinConnection P D) {i : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) :
    let f := fun w => -(higgsPart P i w)
    DbarAt f z 0 ∧ ∃ d, DzAt f z d ∧ DbarAt (fun w => P.dag i w (f w)) z
      (P.dag i z (d + ⁅C.A i z,f z⁆)) := by
  intro f
  have hf (w) (hw : w ∈ (j.e i).target) : DbarAt f w 0 := by
    simpa only [neg_one_smul,neg_zero] using (C.holomorphic i w hw).scale (-1)
  have hs (l : L →ₗ[ℂ] ℂ) : ContDiffAt ℝ ∞ (fun w => l (f w)) z := by
    have ha : AnalyticAt ℂ (fun w => l (f w)) z := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [(j.e i).open_target.eventually_mem hz] with w hw
      have hb := hf w hw l
      rw [map_zero] at hb
      exact hb.hol
    exact (ha.contDiffAt (n := ∞)).restrict_scalars ℝ
  obtain ⟨d,hd⟩ := exists_bar (f := fun w => P.dag i w (f w)) (fun l => dag_smooth P i z hz l f hs)
  have hc : ChernAt P i f z (P.dag i z d) := by
    rw [ChernAt,dag_square]
    exact hd
  refine ⟨hf z hz,_,(chern_in_frame C i z hz _ _).mp hc,?_⟩
  rw [sub_add_cancel,dag_square]
  exact hd

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
