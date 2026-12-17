import ComplexFiberBundle.Geometry.Energy.JacobiGaugeDerivative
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

/-- The relative compact involution is exactly the full exponential of
the smooth Hermitian generator, in the scalar-tested exponential model. -/
theorem generator_exists [IsKilling ℂ L] (P R : HiggsData J)
    (hpair : R.reduction.pair = P.reduction.pair) :
    ∃ s : Sec J, Hermitian P s ∧ ∀ i z, z ∈ (j.e i).target →
        Evolution.frameChange s i z = changeOp P R i z := by
  obtain ⟨s,hs,_⟩ := global_exponential P R hpair
  refine ⟨s,?_,?_⟩
  · intro i z
    by_cases hz : z ∈ (j.e i).target
    · exact (hs i z hz).1
    · rw [s.property.1 i z hz,map_zero]
  · intro i z hz
    have he : doubleAd (s.val i z) = doubled (s.val i z) := by
      ext x
      rw [doubleAd_apply,doubled_apply,two_smul]
    have h := (hs i z hz).2
    rw [he] at h
    ext x
    apply (coord L).injective
    funext k
    exact (exp_series (doubled (s.val i z)) x ((Module.finBasis ℂ L).coord k)).unique
      (h x ((Module.finBasis ℂ L).coord k))

theorem frame_comp (s : Sec J) (i : ι) (z : ℂ) (x : L) :
    Evolution.frameChange s i z x = frame s i z (frame s i z x) := by
  let B := ad ℂ L (s.val i z)
  have h : doubled (s.val i z) = ((2:ℝ):ℂ) • B := by rw [ofReal_ofNat,two_smul]; rfl
  rw [Evolution.frameChange,h,scaled,show (2:ℝ)*1 = 1+1 by norm_num,evolve_add]
  rfl

theorem dagger_half (P : HiggsData J) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {s : L} (hs : P.dag i z s = s) (x : L) :
    P.dag i z (evolve (ad ℂ L s) 1 x) = evolve (ad ℂ L s) (-1) (P.dag i z x) := by
  let f := fun t => P.dag i z (evolve (ad ℂ L s) t x)
  have hh (t : ℝ) : Velocity f ((((-1:ℝ):ℂ) • ad ℂ L s) (f t)) t := by
    refine ((velocity (ad ℂ L s) x t).anti (P.dag i z).toLinearMap).eq ?_
    change P.dag i z ⁅s,evolve (ad ℂ L s) t x⁆ = ((-1:ℝ):ℂ) • ⁅s,f t⁆
    rw [dag_bracket P i z hz,hs,ofReal_neg,ofReal_one,neg_one_smul,lie_skew]
  have he := unique hh 1
  change f 1 = evolve ((((-1:ℝ):ℂ) • ad ℂ L s)) 1 (f 0) at he
  rw [scaled,mul_one,show f 0 = P.dag i z x from by simp [f,evolve_zero]] at he
  exact he

theorem dag_frame (s : Sec J) (hs : Hermitian P s) {i : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) (hq : Evolution.frameChange s i z = changeOp P R i z) (x : L) :
    R.dag i z (frame s i z x) = frame s i z (P.dag i z x) := by
  have he (y : L) : R.dag i z y = Evolution.frameChange s i z (P.dag i z y) := by
    rw [hq,change_apply,dag_square]
  rw [he,frame_comp]
  unfold frame
  rw [dagger_half P hz (hs i z),← evolve_add _ _ 1 (-1),add_neg_cancel,evolve_zero]

theorem dot_frame (s : Sec J) (i : ι) (z : ℂ) (x y : L) :
    dot (frame s i z x) (frame s i z y) = dot x y := by
  let A := ad ℂ L (s.val i z)
  let f := fun r => dot (solve A x r) (solve A y r)
  have h (t : ℝ) : HasDerivAt f 0 t := by
    refine (dot_deriv (f := solve A x) (g := solve A y)
      (u := A (solve A x t)) (w := A (solve A y t)) (velocity A x t)
        (velocity A y t)).congr_deriv ?_
    change dot ⁅s.val i z,solve A x t⁆ (solve A y t) +
      dot (solve A x t) ⁅s.val i z,solve A y t⁆ = 0
    rw [dot,dot,kill,kill,← LieModule.traceForm_apply_lie_apply,
      ← lie_skew (solve A x t) (s.val i z),map_neg,LinearMap.neg_apply,neg_re,add_neg_cancel]
  have he := is_const_of_deriv_eq_zero (f := f) (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) 1 0
  simpa only [f,initial] using! he

end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
