import ComplexFiberBundle.Geometry.HodgeVariation.FiniteJointClasses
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

open CompactJet
open MeasureTheory
open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

variable {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)

variable {W₁ M₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    {K : W₁ →L[ℂ] M₁} {L₀ : W₁ →L[ℂ] FullArray Z μ n}

omit [IsTopologicalGroup G] in
include hw in
/-- Existence of one normalized smooth representative of each
class is enough. Both the coordinate space and the linear lift into
the high equation are obtained here. -/
theorem finite_lifts [CompactSpace S]
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    (lam : ι → ℂ → ℂ) (hlam : ∀ k, ContinuousOn (lam k) (j.e k).target)
    (hs : ∀ y : JointTangent P, ∃ s, base_condition s lam ∧ jointClass P s = y ∧
      ∃ x, K x = 0 ∧ FullRows i (L₀ x) (C.semiRead M s)) :
    ∃ (d : ℕ) (β : (Fin d → ℂ) →ₗ[ℂ] semiharmonicTriples P)
      (T : (Fin d → ℂ) →L[ℂ] W₁),
      Function.Bijective ((jointClass P).comp β) ∧ (∀ h, base_condition (β h) lam) ∧
      (∀ h, K (T h) = 0) ∧ (∀ h, FullRows i (L₀ (T h)) (C.semiRead M (β h))) := by
  let _ : FiniteDimensional ℂ (JointTangent P) := by
    apply finite_joint_classes M lam hlam
    intro y
    obtain ⟨s,hn,he,_⟩ := hs y
    exact ⟨s,hn,he⟩
  obtain ⟨σ,hσ⟩ := C.semiReading M i hw μ n
  have hsel : ∀ y, ∃ s ∈ gaugedTriples P lam, jointClass P s = y ∧
      ∃ x, K x = 0 ∧ L₀ x = σ s := by
    intro y
    obtain ⟨s,hn,he,x,hx,ht⟩ := hs y
    exact ⟨s,hn,he,x,hx,ht.congr (hσ s) (fun _ _ _ => Eventually.of_forall fun _ => rfl)⟩
  obtain ⟨b,t,hb⟩ := select_solutions (gaugedTriples P lam) (jointClass P)
    K.toLinearMap σ L₀.toLinearMap hsel
  let e := (Module.finBasis ℂ (JointTangent P)).equivFun.symm
  refine ⟨_,b.comp e.toLinearMap,(t.comp e.toLinearMap).toContinuousLinearMap,
    ?_,fun h => (hb (e h)).1,fun h => (hb (e h)).2.2.1,?_⟩
  · have he : (jointClass P).comp (b.comp e.toLinearMap) = e.toLinearMap :=
      LinearMap.ext fun h => (hb (e h)).2.1
    rw [he]
    exact e.bijective
  · intro h
    change FullRows i (L₀ (t (e h))) (C.semiRead M (b (e h)))
    have he : L₀ (t (e h)) = σ (b (e h)) := (hb (e h)).2.2.2
    rw [he]
    exact hσ _

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
