import ComplexFiberBundle.Geometry.HodgeVariation.AdjointJointBasis
import ComplexFiberBundle.Geometry.HodgeVariation.SpanningProduct
import ComplexFiberBundle.Geometry.HodgeVariation.JointKernel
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
variable {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a)
    (hf : ∀ (V : TangentField j) (r : FrameTerm D (fieldSymbol V)),
      ∃ X : fields A, ∀ i z, z ∈ (j.e i).target →
        C.field X.val i z = (V.v i z,C.τ.symm (r.val i z)))

open SliceChart
variable {E B N : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    {d : ℕ}
    {I : E →L[ℂ] FullArray Z μ n} {L₀ : FullArray Z μ n →L[ℂ] E}
    {U : B →L[ℂ] E} {V : (Fin d → ℂ) →L[ℂ] E} {D₀ : E →L[ℂ] N}
variable {W₁ M₁ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁] [CompleteSpace M₁]
    {X : Type*} {q : X} {R : FullArray Z μ n → X → Prop}
    {K : W₁ →L[ℂ] M₁} {l : W₁ →L[ℂ] E} {T : (Fin d → ℂ) →L[ℂ] W₁}
open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

include hg hn hf hw in
omit [CompleteSpace E] [CompleteSpace B] [CompleteSpace W₁] [CompleteSpace M₁] [CompleteSpace N] in
/-- The full joint quotient is represented by normalized smooth triples.
Their measured high-level lifts span the low kernel modulo the closure
of actual principal and base velocities. -/
theorem spanning_directions [CompactSpace S] [T2Space S]
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    (hl : Function.LeftInverse L₀ I)
    (ht : range (I.comp U) = closure (C.smoothVelocities (P := P) p i μ n))
    (hd : ∀ z, D₀ z = 0 → I z ∈ closure
      {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)})
    (hm : ∀ s : semiharmonicTriples P, ∃ x, K x = 0 ∧ FullRows i (I (l x)) (C.semiRead M s)) :
    ∃ (d : ℕ) (T : (Fin d → ℂ) →L[ℂ] W₁) (β : (Fin d → ℂ) →ₗ[ℂ] semiharmonicTriples P),
      Function.Bijective ((jointClass P).comp β) ∧
      (∀ h, K (T h) = 0) ∧
      (∀ h, FullRows i (I (l (T h))) (C.semiRead M (β h))) ∧
      ∀ z, D₀ z = 0 → z ∈ closure (range (U.coprod (l.comp T))) := by
  obtain ⟨_,_,_,d,β,hβ,_⟩ := joint_basis M
  obtain ⟨σ,hσ⟩ := C.jointReading M i hw μ n
  let γ := (fromSemiharmonic P).comp β
  let R := I.comp l
  have hsel (v : Fin d → ℂ) : ∃ x ∈ K.ker, R x = σ (γ v) := by
    obtain ⟨x,hx,he⟩ := hm (β v)
    have hr : FullRows i (I (l x)) (C.jointRead M (γ v)) := he
    exact ⟨x,hx,hr.congr (hσ _) (fun _ _ _ => Eventually.of_forall fun _ => rfl)⟩
  obtain ⟨t,ht'⟩ := linear_section K.ker R.toLinearMap (σ.comp γ) hsel
  let T := t.toContinuousLinearMap
  have hT (v : Fin d → ℂ) : I (l (T v)) = σ (γ v) := (ht' v).2
  refine ⟨d,T,β,hβ,fun v => (ht' v).1,?_,?_⟩
  · intro h
    rw [hT]
    exact hσ _
  intro z hz
  let B := U.coprod (l.comp T)
  have hc : closure {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)}
      ⊆ L₀ ⁻¹' closure (range B) := by
    apply closure_minimal _ (isClosed_closure.preimage L₀.continuous)
    rintro y ⟨s,hy⟩
    obtain ⟨v,hv⟩ := hβ.surjective ((jointGauges P).mkQ s)
    have hx := C.smooth_gauge hg hn M i hw hf σ hσ s (γ v) hv.symm
    have hx' : σ s - σ (γ v) ∈ range (I.comp U) := by rw [ht]; exact subset_closure hx
    obtain ⟨g,hg⟩ := hx'
    have he : I (B (g,v)) = y := by
      change I (U g) = _ at hg
      change I (U g + l (T v)) = y
      rw [map_add,hg,hT,sub_add_cancel]
      exact (hσ s).congr hy (fun _ _ _ => Eventually.of_forall fun _ => rfl)
    exact subset_closure ⟨(g,v),(hl _).symm.trans (congrArg L₀ he)⟩
  have h : L₀ (I z) ∈ closure (range B) := hc (hd z hz)
  rwa [hl z] at h

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
