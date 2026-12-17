import ComplexFiberBundle.Geometry.Energy.HarmonicTraceDivergence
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

variable {S : HiggsData J} {fr fs : Hol J} {m : BeltramiRep j} {t : ℝ}

theorem pointwise_bound [IsKilling ℂ L] (C : HitchinConnection P D) (hp : HasPair R)
    (hr : SymmetricPart P R fr) (hs : SymmetricPart P S fs)
    (ht : admissible m t) (hu : Closed C R fr (rotated R fr m t ht))
    {s : Sec J} (her : Hermitian R s)
    (hq : ∀ i z, z ∈ (j.e i).target → Evolution.frameChange s i z = changeOp R S i z)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    density R fr m t i z + 16 * (traceForm (rotated R fr m t ht) s).divergence i z ≤
      density S fs m t i z := by
  let b := (t:ℂ)*higgsFactor*m.v i z
  have hb := ht i z hz
  have hb' : ‖b‖ < 1 := by unfold b; linarith
  obtain ⟨d,hd⟩ := Evolution.Smooth.dbar (f := s.val i) (s.property.2.1 i z hz)
  let c := d + ⁅connectionBar P R fr i z,s.val i z⁆
  have e : four b (fun v => 2 * dot (realForm R fr i z v) (realBar R i z c v)) =
      16 * (traceForm (rotated R fr m t ht) s).divergence i z := by
    rw [divergence C hp hr hu her hz hd,rotated_val R fr m t ht i z hz]
    have ex (v : ℂ) : realBar R i z c v = splitCoeff (R.dag i z c) c v := by
      simp only [realBar,splitCoeff,conj_conj,add_comm]
    simp only [ex,realForm]
    rw [polarize _ _ _ _ hb']
    have h := speed_formula hp hz (realForm_herm R fr i z (structureAt b 1))
      (realForm_herm R fr i z (structureAt b I)) c
    rw [ex,ex] at h
    exact h
  rw [← e]
  have h := four_mono (b := b) hb (p := sq R fr i z) (r := sq S fs i z)
    (v := fun v => 2 * dot (realForm R fr i z v) (realBar R i z c v))
    (competitor hp hr hs her hq hz hd)
  unfold sq at h
  change four b (fun v => dot (splitCoeff (fr.val i z) (R.dag i z (fr.val i z)) v)
    (splitCoeff (fr.val i z) (R.dag i z (fr.val i z)) v)) + _ ≤
    four b (fun v => dot (splitCoeff (fs.val i z) (S.dag i z (fs.val i z)) v)
    (splitCoeff (fs.val i z) (S.dag i z (fs.val i z)) v)) at h
  rw [four_wedge _ _ hb',four_wedge _ _ hb'] at h
  exact h

theorem comparison_all [T2Space X] [Nonempty X] (C : HitchinConnection P D)
    (hpr : R.reduction.pair = P.reduction.pair)
    (hps : S.reduction.pair = P.reduction.pair)
    (hr : SymmetricPart P R fr) (hs : SymmetricPart P S fs)
    (ht : admissible m t) (hu : Closed C R fr (rotated R fr m t ht)) (M : Partition j) :
    energy R M m fr t ≤ energy S M m fs t := by
  let _ := killing C
  obtain ⟨s,her,hq⟩ := generator_exists R S (hps.trans hpr.symm)
  have hp : HasPair R := fun x y => by rw [hpr,metric_killing C]
  have h := integrate M (density R fr m t) (density S fs m t) (fun _ _ => 0)
    (traceForm (rotated R fr m t ht) s) 0
    (density_cont R fr ht) (density_cont S fs ht) (fun _ _ _ => continuousAt_const)
    (fun i z hz => by
      rw [neg_zero,zero_mul,add_zero]
      exact pointwise_bound C hp hr hs ht hu her hq i z hz)
  simpa only [zero_mul,sub_zero] using! h

end Harmonic
end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
