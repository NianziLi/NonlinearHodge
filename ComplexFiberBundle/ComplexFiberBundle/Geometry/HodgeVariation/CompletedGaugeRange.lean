import ComplexFiberBundle.Geometry.HodgeVariation.MeasuredJointKernel
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointJointBasis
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
open CompactJet MeasureTheory
variable (C : Coordinates A H e D) (M : HitchinConnection P D)


open LinearizedHodge SmoothKernel

variable {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)}
    {k : ℕ} (i : α → ι)
    {T : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ k}
    {t : MixedForm J →ₗ[ℂ] MixedArray L μ k}
    (hT : ∀ m b p, FullRows i (T (baseForm m,b,p)) (C.rawRead M m b p))


open Exponential.UnitSection

/-- Forget the equation and retain the three smooth coefficients. -/
def smoothTriple (P : HiggsData J) : jointCycles P →ₗ[ℂ] ((baseForms j) × Bar J × Hol J) where
  toFun s := (basePart P s,⟨s.val.2.1,by
    obtain ⟨m,b,p,h,e⟩ := s.property
    rw [e]
    exact b.property⟩,⟨s.val.2.2,by
    obtain ⟨m,b,p,h,e⟩ := s.property
    rw [e]
    exact p.property⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def measuredGauge (P : HiggsData J)
    (T : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ k) :
    jointGauges P →ₗ[ℂ] Measured T :=
  ((measureIn T).comp (smoothTriple P)).comp (jointGauges P).subtype

variable (hg : ComplexSemisimple H e) {p : FixedTensor ν (ℂ × Z) Z}
    (hn : C.Normal P p) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hf : ∀ (V : TangentField j) (r : FrameTerm D (fieldSymbol V)),
      ∃ X : fields A, ∀ i z, z ∈ (j.e i).target →
        C.field X.val i z = (V.v i z,C.τ.symm (r.val i z)))

include hT hg hn hw hf in
theorem measured_velocity_image :
    Subtype.val '' range (measuredGauge P T) =
      C.smoothVelocities (P := P) p i μ k := by
  ext y
  constructor
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    have he : (jointGauges P).mkQ s.val = (jointGauges P).mkQ 0 := by
      rw [sameClass_iff,sub_zero]
      exact s.property
    obtain ⟨X,hX⟩ := C.gauge_realization hg hn M hf s.val 0 he
    rw [sub_zero] at hX
    refine ⟨X,?_⟩
    have ha : FullRows i (measuredGauge P T s).val (C.jointRead M s.val) := by
      obtain ⟨m,b,q,h,e⟩ := s.val.property
      change FullRows i (T (smoothTriple P s.val)) _
      rw [show s.val = cycleOf h from Subtype.ext e]
      exact hT m b q
    intro a r
    filter_upwards [ha a r] with z hz
    refine hz.trans (spatial_congr ?_ (dirs r))
    filter_upwards [(j.e (i a.1)).open_target.eventually_mem (hw a.1 z.property)] with w hw'
    exact congrArg (projection Z a.2) (hX (i a.1) w hw').symm
  · rintro ⟨X,hX⟩
    obtain ⟨V,u,m,b,q,h⟩ := C.velocity_form hg hn M X
    have he := velocity_deformation M V u m b q
      (fun i z hz => (h i z hz).1) (fun i z hz => (h i z hz).2.1)
      (fun i z hz => (h i z hz).2.2.1)
    let s : jointGauges P :=
      ⟨cycleOf he,V,u,fun i z hz => ⟨(h i z hz).1,(h i z hz).2.1,(h i z hz).2.2.1⟩⟩
    refine ⟨_,⟨s,rfl⟩,?_⟩
    change T (baseForm m,b,q) = y
    apply (hT m b q).congr hX
    intro a z hz
    filter_upwards [(j.e (i a)).open_target.eventually_mem (hw a hz)] with w hw'
    exact (h (i a) w hw').2.2.2.symm

include hT hg hn hw hf in
theorem completed_velocity_image :
    range ((Measured T).subtypeL.comp (Measured (measuredGauge P T)).subtypeL) =
      closure (C.smoothVelocities (P := P) p i μ k) := by
  have hc : IsClosed (Measured T : Set (FullArray Z μ k)) :=
    (LinearMap.range T).isClosed_topologicalClosure
  rw [← C.measured_velocity_image M i hT hg hn hw hf]
  refine Eq.trans ?_ (hc.isClosedEmbedding_subtypeVal.closure_image_eq (range (measuredGauge P T))).symm
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,v.property,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,rfl⟩

include M in
theorem tangent_projection_onto [CompactSpace S] [T2Space S]
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0) :
    Function.Surjective (tangentProjection M) := by
  intro x
  obtain ⟨v,rfl⟩ := (baseChanges j).mkQ_surjective x
  obtain ⟨m,hm⟩ := v.property
  have ev : v = baseForm m := Subtype.ext hm
  rw [ev]
  let η := jointErrorMap P (baseForm m,0,0)
  have hc := remove_error (jointErrorMap_spec P m 0 0) (GaugeSource.rightInverse_spec P h η)
  obtain ⟨s,hs⟩ := admissible_joint_classes P ((jointGauges P).mkQ (cycleOf hc))
  refine ⟨tangentClass M s,?_⟩
  change df P (jointClass P s) = _
  rw [hs]
  rfl

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
