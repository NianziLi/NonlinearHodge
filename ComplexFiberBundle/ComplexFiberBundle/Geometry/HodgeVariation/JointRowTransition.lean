import ComplexFiberBundle.Geometry.HodgeVariation.OrbitAxisClass
import ComplexFiberBundle.Geometry.HodgeVariation.VelocityTransition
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
open MeasureTheory

omit [FiniteDimensional ℂ Z] [IsTopologicalGroup G] in
theorem joint_read_transition (s t : jointCycles P) (i k : ι) (x : S)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source)
    (he : C.jointRead M s k (j.e k x) = C.jointRead M t k (j.e k x)) :
    C.jointRead M s i (j.e i x) = C.jointRead M t i (j.e i x) := by
  obtain ⟨m,b,a,h,h'⟩ := s.property
  obtain ⟨n,c,d,_,k'⟩ := t.property
  simp only [jointRead,h',k',Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq] at he ⊢
  obtain ⟨⟨hm,hb⟩,ha⟩ := he
  rw [hm] at hb
  have hmi : m.v i (j.e i x) = n.v i (j.e i x) := by
    apply mul_left_cancel₀ (right_ne_zero_of_mul_eq_one (jac_chain i k x hi hk))
    rw [m.law i k x hi hk,n.law i k x hi hk,hm]
  rw [hmi,b.property.2.2 i k x hi hk,c.property.2.2 i k x hi hk,
    a.property.2.2 i k x hi hk,d.property.2.2 i k x hi hk,ha,sub_left_inj.mp hb]
  simp

variable {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a)

omit [IsTopologicalGroup G] in
include hw hc in
theorem joint_read_of_rows [∀ a, Measure.IsOpenPosMeasure (μ a)]
    {s t : jointCycles P} {y : FullArray Z μ n}
    (hs : FullRows i y (C.jointRead M s)) (ht : FullRows i y (C.jointRead M t)) :
    ∀ k z, z ∈ (j.e k).target → C.jointRead M s k z = C.jointRead M t k z := by
  intro k z hz
  obtain ⟨a,ha,hz'⟩ := hc ((j.e k).symm z)
  have hx := hs.eq ht (fun a => (C.continuous_jointRead M s (i a)).mono (hw a))
    (fun a => (C.continuous_jointRead M t (i a)).mono (hw a)) a hz'
  have h := C.joint_read_transition M s t k (i a) ((j.e k).symm z)
    ((j.e k).map_target hz) ha hx
  rwa [(j.e k).right_inv hz] at h

include hg hn hw hc in
/-- If an infinitesimal action has a smooth primitive whenever its
velocity is smooth, the measured semiharmonic quotient has no
additional vertical directions in this completion. -/
theorem class_vanishes_on_completed_orbit [∀ a, Measure.IsOpenPosMeasure (μ a)]
    {s : semiharmonicTriples P} {y : FullArray Z μ n}
    (hs : FullRows i y (C.semiRead M s))
    (ht : ∃ (X : fields A) (t : jointCycles P),
      FullRows i y (C.jointRead M t) ∧ ∀ k z, z ∈ (j.e k).target →
        readValue C (C.coefficient P) (fixedOrbit A p X) k z = C.jointRead M t k z) :
    tangentClass M s = 0 := by
  obtain ⟨X,t,hrow,he⟩ := ht
  have hs' : FullRows i y (C.jointRead M (fromSemiharmonic P s)) := hs
  apply C.axis_class_vanishes hg hn M s X
  intro k z hz
  exact (he k z hz).trans (C.joint_read_of_rows M i hw hc hrow hs' k z hz)

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
