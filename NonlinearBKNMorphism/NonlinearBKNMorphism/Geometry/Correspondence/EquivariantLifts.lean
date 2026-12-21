import NonlinearBKNMorphism.Geometry.Correspondence.GaugeAdjoint
import NonlinearBKNMorphism.Geometry.Coupling.AssociatedComoment

/-!
# Descent of adjoint-valued sections

A compatible family of coefficients, one per reduced frame and base
point, determines a unique equivariant function on the compact
principal bundle. Smoothness of a choice of frames is unnecessary.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated.Reduction

open scoped Manifold ContDiff
variable {K G P Q Y S Z I : Type*} [Group K] [Group G]
    [MulAction K P] [MulAction G Q] [MulAction K Y] [MulAction G Y]
    [TopologicalSpace K] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [ChartedSpace Z K] [LieGroup 𝓘(ℝ,Z) ∞ K]
    (R : Reduction K G P Q Y S)

theorem descend_lifts (U : I → Set S) (e : I → S → P) (β : I → S → Z)
    (cover : ∀ s, ∃ i, s ∈ U i)
    (projects : ∀ i s, R.π (R.embed (e i s)) = s)
    (change : ∀ i j s, s ∈ U i → s ∈ U j → ∀ k : K, k • e i s = e j s →
      β j s = adjoint Z k (β i s)) :
    ∃! ξ : Lifts K P Z, ∀ i s, s ∈ U i → ξ.val (e i s) = β i s := by
  have rep : ∀ p : P, ∃ i : I, ∃ s ∈ U i, ∃ k : K, k • e i s = p := by
    intro p
    let s := R.π (R.embed p)
    obtain ⟨i,hi⟩ := cover s
    exact ⟨i,s,hi,R.small _ _ (projects i s)⟩
  have agg : ∀ p : P, ∃ z : Z, ∀ (i : I) (s : S), s ∈ U i →
      ∀ k : K, k • e i s = p → z = adjoint Z k (β i s) := by
    intro p
    obtain ⟨j,s,hj,l,rfl⟩ := rep p
    refine ⟨adjoint Z l (β j s),?_⟩
    intro i t hi k hk
    have hst := congrArg (R.π ∘ R.embed) hk
    simp only [Function.comp_apply,R.intertwine,R.invariant,projects] at hst
    subst t
    have he : (l⁻¹ * k) • e i s = e j s := by
      rw [mul_smul,hk,inv_smul_smul]
    rw [change i j s hi hj _ he,← adjoint_mul_apply,mul_inv_cancel_left]
  choose f hf using agg
  have hf' : f ∈ Lifts K P Z := by
    intro a p
    obtain ⟨i,s,hi,k,rfl⟩ := rep p
    rw [hf _ i s hi k rfl,← adjoint_mul_apply]
    exact hf _ i s hi _ (mul_smul a k _)
  refine ⟨⟨f,hf'⟩,?_,?_⟩
  · intro i s hi
    exact (hf _ i s hi 1 (one_smul K _)).trans (adjoint_one_apply _)
  · intro g hg
    apply Subtype.ext
    funext p
    obtain ⟨i,s,hi,k,rfl⟩ := rep p
    exact (g.property k _).trans ((congrArg (adjoint Z k) (hg i s hi)).trans
      (hf _ i s hi k rfl).symm)

end NonlinearBKNMorphism.Coupling.Associated.Reduction
