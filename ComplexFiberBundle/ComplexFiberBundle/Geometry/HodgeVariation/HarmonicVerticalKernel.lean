import ComplexFiberBundle.Geometry.Energy.VerticalHarmonicSpace
noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

namespace ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}


variable (M : HitchinConnection P D)

theorem harmonic_pair (v : V P) :
    JointDolbeault.HarmonicPair P ⟨v.val.1,(toCycle P v).property.1⟩
      ⟨v.val.2,(toCycle P v).property.2.1⟩ := by
  refine ⟨(toCycle P v).property,?_⟩
  intro i z hz
  have hd := (toCycle P (C P v)).property.2.2 i z hz
  change DbarAt ((C P v).val.2 i) z
    (higgsFactor • ⁅P.H.a i z, (C P v).val.1 i z⁆) at hd
  have he : (C P v).val.2 i = fun w => -P.dag i w (v.val.1 i w) :=
    funext (fun w => (C_apply P v i w).2)
  rw [he,(C_apply P v i z).1, ← smul_lie] at hd
  change ChernAt P i (v.val.1 i) z ⁅compactAdjoint P i z (higgsPart P i z),v.val.2 i z⁆
  unfold ChernAt
  rw [← dag_in_reduction,dag_bracket P i z hz,dag_square]
  rw [← lie_skew]
  simpa only [higgsPart,neg_one_smul,neg_neg] using hd.scale (-1 : ℂ)

def verticalMap : V P →ₗ[ℂ] LinearMap.ker (tangentProjection M) where
  toFun v := ⟨tangentClass M (representative
    ((semiharmonic_at_zero P _ _).mpr (harmonic_pair v))),by
    change df P (fiberMap P (toClass P v)) = 0
    exact fiberMap_vertical P (toClass P v)⟩
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    change fiberMap P (toClass P (v+w)) = fiberMap P (toClass P v) + fiberMap P (toClass P w)
    rw [map_add,map_add]
  map_smul' r v := by
    apply Subtype.ext
    apply Subtype.ext
    change fiberMap P (toClass P (r • v)) = r • fiberMap P (toClass P v)
    rw [map_smul,map_smul]

theorem verticalMap_class (v : V P) :
    sliceCoordinates M (verticalMap M v).val = fiberMap P (toClass P v) := rfl

variable [T2Space X] [CompactSpace X]

/-- For a vertical orbit with exact flat derivative, the Hermitian
primitive yields a holomorphic gauge primitive of the rotated pair. -/
theorem verticalMap_injective : Function.Injective (verticalMap M) := by
  suffices ∀ v, verticalMap M v = 0 → v = 0 by
    intro v w e
    exact sub_eq_zero.mp (this (v-w) (by rw [map_sub,e,sub_self]))
  intro v hv
  let w := representative ((semiharmonic_at_zero P _ _).mpr (harmonic_pair v))
  have he : tangentClass M w = 0 := congrArg Subtype.val hv
  have hz : velocity (0 : semiharmonicTriples P) = 0 := by
    have h := velocitySub (0 : semiharmonicTriples P) 0
    have e₀ := congrArg (fun u : semiharmonicTriples P => velocity u)
      (sub_self (0 : semiharmonicTriples P))
    exact e₀.symm.trans (h.trans (sub_self _))
  have hd := descent M w 0 (he.trans (map_zero _).symm)
  rw [hz,map_zero] at hd
  obtain ⟨s,_,hs⟩ := hermitian_of_exact w hd
  have hf : (2:ℂ) * higgsFactor = -I := by
    rw [higgsFactor,← mul_div_assoc,mul_one,div_eq_iff
      (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) I_ne_zero)]
    ring_nf
    simp [I_sq]
  have hg : toClass P (A P v) = 0 := by
    change (gauges P.H).mkQ (toCycle P (A P v)) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    refine ⟨((2:ℂ) • s).val,((2:ℂ) • s).property,?_,?_⟩
    · intro i z h
      have h₀ := (hs i z h).1.scale (2 : ℂ)
      change DbarAt (fun u => (2:ℂ) • s.val i u) z
        ((2:ℂ) • (higgsFactor • (-P.dag i z (v.val.2 i z) + (0 : ℂ) • _))) at h₀
      rw [zero_smul,add_zero,smul_smul,hf,neg_smul,smul_neg,neg_neg] at h₀
      change DbarAt _ z ((A P v).val.1 i z)
      rw [(A_apply P v i z).1]
      exact h₀
    · intro i z
      change (A P v).val.2 i z = higgsFactor • ⁅P.H.a i z,(2:ℂ) • s.val i z⁆
      by_cases h : z ∈ (j.e i).target
      · rw [(A_apply P v i z).2,← smul_lie,lie_smul]
        change _ = (2:ℂ) • ⁅higgsPart P i z,s.val i z⁆
        rw [(hs i z h).2,smul_smul,hf]
        rfl
      · have h₀ : (A P v).val.2 i z = 0 := (toCycle P (A P v)).property.2.1.1 i z h
        rw [h₀,s.property.1 i z h,smul_zero,lie_zero,smul_zero]
  have ha := toClass_injective P (hg.trans (map_zero _).symm)
  have hh := A_sq P v
  rw [ha,map_zero,eq_comm,neg_eq_zero] at hh
  exact hh

omit [T2Space X] [CompactSpace X] in
theorem verticalMap_onto : Function.Surjective (verticalMap M) := by
  intro u
  obtain ⟨a,ha⟩ := vertical_represented M u.val u.property
  refine ⟨a,Subtype.ext ((sliceCoordinates_injective M) ?_)⟩
  rw [verticalMap_class M a,toClass_eq P a]
  exact ha.symm

def intoKernel : V P ≃ₗ[ℂ] LinearMap.ker (tangentProjection M) :=
  LinearEquiv.ofBijective (verticalMap M) ⟨verticalMap_injective M,verticalMap_onto M⟩

theorem intoKernel_class (v : V P) :
    sliceCoordinates M (intoKernel M v).val = fiberMap P (toClass P v) := rfl

omit [T2Space X] [CompactSpace X] in
theorem anti_linear (P : HiggsData J) (t : ℂ) (u : V P) :
    A P (t • u) = conj t • A P u := by
  apply Subtype.ext
  apply Prod.ext
  · funext i z
    change (A P (t • u)).val.1 i z = conj t • (A P u).val.1 i z
    rw [(A_apply P (t • u) i z).1,(A_apply P u i z).1]
    change I • P.dag i z (t • u.val.2 i z) = _
    rw [map_smulₛₗ,smul_comm I]
  · funext i z
    change (A P (t • u)).val.2 i z = conj t • (A P u).val.2 i z
    rw [(A_apply P (t • u) i z).2,(A_apply P u i z).2]
    change (-I) • P.dag i z (t • u.val.1 i z) = _
    rw [map_smulₛₗ,smul_comm (-I)]

end ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
end
