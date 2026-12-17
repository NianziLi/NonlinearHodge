import ComplexFiberBundle.Geometry.Energy.TransportedHermitianComponent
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

theorem killing [Nonempty X] (C : HitchinConnection P D) : IsKilling ℂ L := by
  obtain ⟨w⟩ := ‹Nonempty X›
  obtain ⟨i,hi⟩ := j.cover w
  let z := j.e i w
  have hz : z ∈ (j.e i).target := (j.e i).map_source hi
  constructor
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  by_contra hn
  have h : kill (P.dag i z x) x = 0 :=
    (LieIdeal.mem_killingCompl ℂ L ⊤).mp hx _ (LieSubmodule.mem_top _)
  have hp := fiberMetric_pos P i z hz x hn
  rw [fiberMetric,metric_killing C,h,zero_re] at hp
  exact lt_irrefl _ hp

/-- Relative-metric expression of the Hermitian part of the *same*
flat connection D in the new reduction R. Write Q=†_R †_P. Since the
adjoint connection is Q D^{†_P} Q⁻¹, the (0,1) component of twice the
Hermitian part, composed on the right with Q, is
ad(q*) Q + Q ad(q*) + ∂̄Q in the central holomorphic adjoint frame. -/
def SymmetricPart (P R : HiggsData J) (a : Hol J) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∀ x : L,
    let Q := changeOp P R i z
    let b := R.dag i z (a.val i z)
    let u := adjointPart P i z
    DbarAt (fun w => changeOp P R i w x) z (⁅b+b-u,Q x⁆ - Q ⁅u,x⁆)

theorem symmetric_unique [IsKilling ℂ L] {a b : Hol J}
    (ha : SymmetricPart P R a) (hb : SymmetricPart P R b) : a = b := by
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · let g := fun y => y + y - adjointPart P i z
    have he : g (R.dag i z (a.val i z)) = g (R.dag i z (b.val i z)) := by
      apply MetricJet.rightAd_injective
      apply LinearMap.ext
      intro y
      let x := P.dag i z (R.dag i z y)
      have hx : changeOp P R i z x = y := by
        simp only [x,change_apply,dag_square]
      have hh := sub_left_inj.mp (dbarUnique P (ha i z hz x) (hb i z hz x))
      rw [hx] at hh
      change ⁅y,g _⁆ = ⁅y,g _⁆
      rw [← lie_skew y,← lie_skew y,hh]
    have h' := sub_left_inj.mp he
    rw [← two_smul ℂ,← two_smul ℂ] at h'
    exact (R.dag i z).injective
      ((smul_right_injective L (show (2:ℂ) ≠ 0 by norm_num)) h')
  · rw [a.property.1 i z hz,b.property.1 i z hz]

theorem central_symmetric (P : HiggsData J) : SymmetricPart P P (central P) := by
  intro i z _ x
  simp only [change_apply,dag_square,central,adjointPart,add_sub_cancel_right,sub_self]
  intro l
  rw [map_zero]
  exact ⟨0,hasFDerivAt_const _ _,by simp⟩

theorem symmetric_transform (s : Sec J) (hs : Hermitian P s)
    (hq : ∀ i z, z ∈ (j.e i).target → Evolution.frameChange s i z = changeOp P R i z) :
    SymmetricPart P R (transform s ((ray P s hs).q 1)) := by
  intro i z hz x
  have hh := gaugeDerivative P s hs i z hz x
  have he : (fun w => Evolution.frameChange s i w x) =ᶠ[𝓝 z] fun w => changeOp P R i w x := by
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    rw [hq i w hw]
  simp only [terminal,hq i z hz] at hh
  simp only [transform_val,dag_frame s hs hz (hq i z hz)]
  intro l
  obtain ⟨T,hT,hb⟩ := hh l
  exact ⟨T,hT.congr_of_eventuallyEq (he.symm.fun_comp l),hb⟩

theorem existence [Nonempty X] (C : HitchinConnection P D) (R : HiggsData J)
    (hp : R.reduction.pair = P.reduction.pair) : ∃! a : Hol J, SymmetricPart P R a := by
  let _ := killing C
  obtain ⟨s,hs,hq⟩ := generator_exists P R hp
  exact ⟨_,symmetric_transform s hs hq,fun _ hb => symmetric_unique hb (symmetric_transform s hs hq)⟩

end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
