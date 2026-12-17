import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}


variable {D : PrincipalJet J}

open LinearizedHodge RotateSemiharmonicLift.HiggsData

/-- The adjoint equation on arbitrary smooth adjoint-valued forms,
written on the original frames with a named first derivative. -/
def AdjointEquation (P : HiggsData J) : Prop :=
  ∀ (b : Bar J) (p : Hol J), ∃ (s : Sec J) (a : Bar J),
    ∀ i z, z ∈ (j.e i).target →
      DbarAt (s.val i) z (a.val i z) ∧
      ChernAt P i (fun w => b.val i w - a.val i w) z
        ⁅adjointPart P i z,p.val i z - ⁅higgsPart P i z,s.val i z⁆⁆

theorem adjust_cycle {m : BeltramiRep j} {b : Bar J} {p : Hol J}
    (h : DeformationEquation P m b p)
    (s : Sec J) (a : Bar J)
    (he : ∀ i z, z ∈ (j.e i).target →
      DbarAt (s.val i) z (a.val i z) ∧
      ChernAt P i (fun w => b.val i w - a.val i w) z
        ⁅adjointPart P i z,p.val i z - ⁅higgsPart P i z,s.val i z⁆⁆) :
    ∃ (p' : Hol J) (h' : Semiharmonic P m (b-a) p'),
      jointClass P (representative h') = (jointGauges P).mkQ (cycleOf h) := by
  let t : Hol J := ⟨fun i z => ⁅s.val i z,higgsPart P i z⁆,
    mixedBracket s ⟨higgsPart P,q_form P⟩⟩
  have had : Semiharmonic P m (b-a) (p+t) := by
    constructor
    · intro i z hz
      obtain ⟨d,hd,hp⟩ := h i z hz
      refine ⟨d,hd,?_⟩
      change DbarAt (fun w => p.val i w + ⁅s.val i w,higgsPart P i w⁆) z
        (⁅higgsPart P i z,b.val i z - a.val i z⁆ + d)
      have hb := barBracketHol P i z hz (he i z hz).1
      rw [← lie_skew (a.val i z)] at hb
      rw [lie_sub,sub_add_eq_add_sub,sub_eq_add_neg]
      exact DbarAt.add hp hb
    · intro i z hz
      change ChernAt P i (fun w => b.val i w - a.val i w) z
        ⁅adjointPart P i z,p.val i z + ⁅s.val i z,higgsPart P i z⁆⁆
      rw [← lie_skew (s.val i z),← sub_eq_add_neg]
      exact (he i z hz).2
  refine ⟨_,had,Eq.symm ?_⟩
  apply (sameClass_iff P (cycleOf h) (fromSemiharmonic P (representative had))).mpr
  let V : TangentField j := {
    v _ _ := 0
    smooth _ _ _ := contDiffAt_const
    law := by intros; simp }
  refine ⟨V,s,?_⟩
  intro i z hz
  constructor
  · change ScalarBar (fun _ => 0) z (m.v i z - m.v i z)
    rw [sub_self]
    exact ScalarBar.fixed z 0
  constructor
  · change DbarAt (s.val i) z (b.val i z - (b.val i z - a.val i z) -
      ⁅adjointPart P i z,(0 : ℂ) • higgsPart P i z⁆)
    rw [sub_sub_cancel,zero_smul,lie_zero,sub_zero]
    exact (he i z hz).1
  · change ChernAt P i (fun w => (0 : ℂ) • higgsPart P i w) z
      (p.val i z - (p.val i z + ⁅s.val i z,higgsPart P i z⁆) -
        ⁅higgsPart P i z,s.val i z⁆)
    rw [← lie_skew (s.val i z),← sub_eq_add_neg,sub_sub_cancel,sub_self]
    unfold ChernAt
    simp only [zero_smul,map_zero]
    exact DbarAt.zero z

/-- The fixed adjoint equation suffices for all moving-base classes;
the curve coefficient of the chosen cycle stays unchanged. -/
theorem surjective_joint_class (hA : AdjointEquation P) :
    Function.Surjective (jointClass P) := by
  intro u
  obtain ⟨r,rfl⟩ := (jointGauges P).mkQ_surjective u
  obtain ⟨m,b,p,h,e⟩ := r.property
  obtain ⟨s,a,he⟩ := hA b p
  obtain ⟨p',h',hh⟩ := adjust_cycle h s a he
  exact ⟨representative h',hh.trans (congrArg (jointGauges P).mkQ (Subtype.ext e.symm))⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
