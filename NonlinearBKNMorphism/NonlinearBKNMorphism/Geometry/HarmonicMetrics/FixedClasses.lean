import NonlinearBKNMorphism.Algebra.LieTheory.CartanAdjointWeightFlow

open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow

namespace ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

/-- Each fixed class in a quotient of the adjoint representation has a fixed
representative. In coordinates the representative differs from the original
vector by an element of the given invariant subspace. -/
def FixedClasses {G E Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    (c : ExpChart G E) (ρ : Γ →* G) : Prop :=
  ∀ N : Submodule ℂ E, (∀ γ, ∀ v ∈ N, c.Ad (ρ γ) v ∈ N) →
    ∀ X : E, (∀ γ, c.Ad (ρ γ) X - X ∈ N) →
      ∃ B : E, B - X ∈ N ∧ ∀ γ, c.Ad (ρ γ) B = B

end ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
