import ComplexFiberBundle.Geometry.HodgeVariation.TransportCompactChoice

noncomputable section

open LieAlgebra
open scoped ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {D : PrincipalJet J}

/-- The change of adjoint is a complex linear equivalence. -/
private def changeEquiv (P R : HiggsData J) (i : ι) (z : ℂ) : L ≃ₗ[ℂ] L where
  toLinearMap := changeOp P R i z
  invFun := changeOp R P i z
  left_inv v := by
    change changeOp R P i z (changeOp P R i z v) = v
    rw [change_apply,change_apply,dag_square,dag_square]
  right_inv v := by
    change changeOp P R i z (changeOp R P i z v) = v
    rw [change_apply,change_apply,dag_square,dag_square]

private theorem conjugate_pair (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (a b : L) :
    P.reduction.pair (P.dag i z a) (P.dag i z b) = starRingEnd ℂ (P.reduction.pair a b) := by
  have h := fiberMetric_symm P i z hz a (P.dag i z b)
  rw [fiberMetric,fiberMetric,dag_square,P.reduction.symmetric b a] at h
  exact h

/-- Reflect a compact reduction through the central one. The product of
two adjoints acts on its compact frames and respects their overlap maps. -/
theorem reflected_choice (P : HiggsData J) (K : Choices P) :
    ∃ K' : Choices P, ∀ i z, z ∈ (j.e i).target → ∀ v,
      (alter P K').dag i z v = P.dag i z ((alter P K).dag i z (P.dag i z v)) := by
  let R := alter P K
  have hp : R.reduction.pair = P.reduction.pair := K.property
  let E := changeEquiv R P
  let F (i : ι) (z : ℂ) := (R.reduction.frame i z).trans (E i z)
  have eg (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source)
      (u : L) : E i (j.e i x) (J.g i k x u) = J.g i k x (E k (j.e k x) u) := by
    change P.dag i _ (R.dag i _ (J.g i k x u)) = _
    rw [dag_glue R i k x hi hk,dag_glue P i k x hi hk]
    rfl
  have hf : ∃ K' : Choices P, ∀ i z, z ∈ (j.e i).target → ∀ v,
      (alter P K').dag i z (F i z v) = F i z (-R.reduction.cartan v) := by
    apply choice_of_compact_frames P R.reduction hp F
    · intro i z hz v
      exact SmoothAt.apply (R.reduction.frameSmooth i z hz v) (E i) (change_smooth R P i hz)
    · intro i z hz v
      exact SmoothAt.apply (change_smooth P R i hz v)
        (fun w => (R.reduction.frame i w).symm) (R.reduction.inverseSmooth i z hz)
    · intro i z hz u v
      change changeOp R P i z (R.reduction.frame i z ⁅u,v⁆) = _
      rw [R.reduction.frameLie i z hz,change_bracket R P i z hz]
      rfl
    · intro i z hz u v
      have h (a b : L) : R.reduction.pair (E i z a) (E i z b) = R.reduction.pair a b := by
        change R.reduction.pair (P.dag i z (R.dag i z a)) (P.dag i z (R.dag i z b)) = _
        rw [hp,conjugate_pair P i z hz,← hp,conjugate_pair R i z hz,starRingEnd_self_apply]
      exact (h _ _).trans (R.reduction.framePair i z hz u v)
    · intro i k x hi hk u
      have e (v : L) : (F i (j.e i x)).symm (J.g i k x (F k (j.e k x) v)) =
          (R.reduction.frame i (j.e i x)).symm
            (J.g i k x (R.reduction.frame k (j.e k x) v)) := by
        change (R.reduction.frame i _).symm ((E i _).symm
          (J.g i k x (E k _ (R.reduction.frame k _ v)))) = _
        rw [← eg i k x hi hk,LinearEquiv.symm_apply_apply]
      rw [e,e]
      exact R.reduction.compactTransition i k x hi hk u
  obtain ⟨K',hK'⟩ := hf
  refine ⟨K',?_⟩
  intro i z hz v
  have eq (a : L) : (alter P K').dag i z (E i z a) = E i z (R.dag i z a) := by
    have h := hK' i z hz ((R.reduction.frame i z).symm a)
    rw [show F i z ((R.reduction.frame i z).symm a) = E i z a from
      congrArg (E i z) (LinearEquiv.apply_symm_apply _ _)] at h
    exact h
  have h := eq (R.dag i z (P.dag i z v))
  rw [dag_square] at h
  change (alter P K').dag i z (P.dag i z (R.dag i z (R.dag i z (P.dag i z v)))) = _ at h
  rw [dag_square,dag_square] at h
  exact h

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic
