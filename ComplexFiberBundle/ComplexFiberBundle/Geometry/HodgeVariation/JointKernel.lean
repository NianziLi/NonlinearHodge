import ComplexFiberBundle.Geometry.HodgeVariation.JointClosure
import ComplexFiberBundle.Geometry.HodgeVariation.RegularSlice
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
include hg hn hf hw hc in
/-- The low kernel is split using the actual joint classes. Smooth
solutions are required to be dense, and the smooth quotient coordinates
refer only to the algebraic joint Dolbeault quotient. -/
theorem joint_kernel [∀ a, Measure.IsOpenPosMeasure (μ a)]
    (hreg : C.OrbitRegular M p i μ n)
    (σ : jointCycles P →ₗ[ℂ] FullArray Z μ n)
    (hσ : ∀ s, FullRows i (σ s) (C.jointRead M s))
    (β : (Fin d → ℂ) →ₗ[ℂ] jointCycles P)
    (hβ : Function.Bijective ((jointGauges P).mkQ.comp β))
    (hl : Function.LeftInverse L₀ I)
    (ht : range (I.comp U) = closure (C.smoothVelocities (P := P) p i μ n))
    (hs : Function.Surjective D₀) (hi : Function.Injective U)
    (hu : ∀ g, D₀ (U g) = 0) (hv : ∀ h, D₀ (V h) = 0)
    (hV : ∀ h, I (V h) = σ (β h))
    (hd : ∀ z, D₀ z = 0 → I z ∈ closure (range σ)) :
    ∃ e : ((B × (Fin d → ℂ)) × N) ≃L[ℂ] E,
      (∀ v, e (v,0) = U v.1 + V v.2) ∧ ∀ v w, D₀ (e (v,w)) = w := by
  have hclosed : IsClosed (range U) := by
    have he : range U = I ⁻¹' range (I.comp U) := by
      ext z
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨g,rfl⟩
      · rintro ⟨g,hg⟩
        exact ⟨g,hl.injective hg⟩
    rw [he,ht]
    exact isClosed_closure.preimage I.continuous
  apply split_kernel D₀ U V hs hi hclosed hu hv _ (range (L₀ ∘ σ))
  · intro z hz
    have hm : closure (range σ) ⊆ L₀ ⁻¹' closure (range (L₀ ∘ σ)) := by
      apply closure_minimal _ (isClosed_closure.preimage L₀.continuous)
      rintro y ⟨s,rfl⟩
      exact subset_closure ⟨s,rfl⟩
    have h : L₀ (I z) ∈ closure (range (L₀ ∘ σ)) := hm (hd z hz)
    rwa [hl z] at h
  · rintro z ⟨s,rfl⟩
    obtain ⟨v,hv'⟩ := hβ.surjective ((jointGauges P).mkQ s)
    have hx := C.smooth_gauge hg hn M i hw hf σ hσ s (β v) hv'.symm
    have hx' : σ s - σ (β v) ∈ range (I.comp U) := by rw [ht]; exact subset_closure hx
    obtain ⟨g,hg⟩ := hx'
    refine ⟨g,v,?_⟩
    have he : I (U g + V v) = σ s := by
      change I (U g) = _ at hg
      rw [map_add,hg,hV,sub_add_cancel]
    exact (hl _).symm.trans (congrArg L₀ he)
  · rintro v ⟨g,hg'⟩
    have hx : σ (β v) - σ (β 0) ∈ closure (C.smoothVelocities (P := P) p i μ n) := by
      rw [← ht,← hV v,map_zero,map_zero,sub_zero,← hg']
      exact ⟨g,rfl⟩
    exact hβ.injective ((C.closure_iff_gauge hg hn M i hw hc hf hreg σ hσ (β v) (β 0)).mp hx)

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
