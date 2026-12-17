import ComplexFiberBundle.Geometry.HodgeVariation.OrbitAxisForm
import ComplexFiberBundle.Geometry.HodgeVariation.LinearJointMeasurements
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    (M : HitchinConnection P D)

open CompactJet Exponential.UnitSection
include hg hn in
theorem axis_class_vanishes (s : semiharmonicTriples P) (X : fields A)
    (hex : ∀ i z, z ∈ (j.e i).target →
      readValue C (C.coefficient P) (fixedOrbit A p X) i z = C.semiRead M s i z) :
    tangentClass M s = 0 := by
  have hv : C.Reads P (fixedOrbit A p X) (semiJet M s) := by
    intro i z hz r
    have h := hex i z hz
    rw [readValue,dite_eq_left hz] at h
    change ((r (1,0)).1,(r (1,0)).2 - (r (1,0)).1.1 •
      ((2 * Complex.I)⁻¹ • C.coefficient P i z)) =
        ((s.val.1 i z,C.τ.symm (s.val.2.1.val i z - s.val.1 i z • M.A i z)),
          C.τ.symm (s.val.2.2.val i z)) at h
    obtain ⟨hpair,hψ⟩ := Prod.mk.inj h
    have hm := congrArg Prod.fst hpair
    have hB := congrArg Prod.snd hpair
    refine ⟨hm,?_,fun t => ?_⟩
    · exact (congrArg C.τ hB).trans (LinearEquiv.apply_symm_apply C.τ _)
    · have ht : (r (t,0)).2 =
          t • ((r (1,0)).2 - (r (1,0)).1.1 • ((2 * Complex.I)⁻¹ • C.coefficient P i z)) +
          star t • ((r (1,0)).1.1 • ((2 * Complex.I)⁻¹ • C.coefficient P i z)) :=
        C.orbit_form_axis hg hn X i z hz t
      change (r (1,0)).1.1 = s.val.1 i z at hm
      change C.τ (r (t,0)).2 =
        t • s.val.2.2.val i z + star t • (s.val.1 i z • higgsPart P i z)
      rw [ht,hψ,hm,map_add,map_smul,map_smul,LinearEquiv.apply_symm_apply,
        map_smul,map_smul]
      change _ + star t • (s.val.1 i z • ((2 * Complex.I)⁻¹ •
        C.τ (C.τ.symm ((2 * Complex.I) • higgsPart P i z)))) = _
      rw [LinearEquiv.apply_symm_apply,inv_smul_smul₀
        (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero)]
  have hw : C.Reads P 0 (semiJet M 0) := by
    intro i z hz r
    change (0 : ℂ) = 0 ∧ C.τ 0 = (0 : L) - (0 : ℂ) • M.A i z ∧
      ∀ t : ℂ, C.τ 0 = t • (0 : L) + star t • ((0 : ℂ) • higgsPart P i z)
    simp
  simpa only [map_zero] using
    C.equal_tangent hg hn M hv hw ⟨X,(sub_zero _).symm⟩
end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
