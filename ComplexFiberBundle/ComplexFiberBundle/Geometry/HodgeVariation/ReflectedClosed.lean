import ComplexFiberBundle.Geometry.HodgeVariation.ReflectedComponents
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

open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

/-- The (1,0)-derivative can be obtained by testing the (0,1)-derivative
after one fixed compact conjugation. -/
theorem smooth_dz_at (P : HiggsData J) (i : ι) {z : ℂ} {f : ℂ → L} (hf : Smooth f z) :
    ∃ d, DzAt f z d := by
  let s (l : L →ₗ[ℂ] ℂ) : L →ₗ[ℂ] ℂ :=
    { toFun x := conj (l (P.dag i z x))
      map_add' x y := by simp only [map_add]
      map_smul' a x := by
        simp only [map_smulₛₗ,map_mul,starRingEnd_self_apply,
          RingHom.id_apply,smul_eq_mul] }
  have he : Smooth (fun w => P.dag i z (f w)) z := by
    intro l
    have h := Complex.conjCLE.contDiff.contDiffAt.comp z (hf (s l))
    change ContDiffAt ℝ ∞ (fun w => conj (conj (l (P.dag i z (f w))))) z at h
    simpa only [starRingEnd_self_apply] using h
  obtain ⟨b,hb⟩ := he.dbar
  refine ⟨P.dag i z b,fun l => ?_⟩
  have e := hb (s l)
  change ScalarBar (fun w => conj (l (P.dag i z (P.dag i z (f w))))) z
    (conj (l (P.dag i z b))) at e
  simpa only [dag_square] using e

/-- Recover the closedness equation from its skew-adjoint form. -/
theorem closed_of_anti (C : HitchinConnection P D) {a u : Hol J}
    (ha : SymmetricPart P R a)
    (h : ∀ i z, z ∈ (j.e i).target → ∃ b, DbarAt (u.val i) z b ∧
      R.dag i z (b + ⁅connectionBar P R a i z,u.val i z⁆) =
        -(b + ⁅connectionBar P R a i z,u.val i z⁆)) :
    Closed C R a u := by
  intro i z hz
  obtain ⟨b,hb,he⟩ := h i z hz
  obtain ⟨c,hc⟩ := smooth_dz_at P i (f := fun w => R.dag i w (u.val i w))
    ((barStar R u).property.2.1 i z hz)
  refine ⟨b,c,hb,hc,?_⟩
  have ht := new_metric C ha hz hc
  simp only [dag_square] at ht
  have hq := eq_sub_iff_add_eq.mp (dbarUnique P hb ht)
  rw [hq,dag_square] at he
  exact (congrArg (fun y => b + ⁅connectionBar P R a i z,u.val i z⁆ + y) (he.trans (congrArg Neg.neg hq.symm))).trans (add_neg_cancel _)

end Harmonic
end Reduction
end Dirichlet
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
