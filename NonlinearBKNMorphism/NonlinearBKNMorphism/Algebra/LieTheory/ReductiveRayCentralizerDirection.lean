import NonlinearBKNMorphism.Algebra.LieTheory.CentralizingCartanProjection
import NonlinearBKNMorphism.Algebra.LieTheory.ReductiveFixedClassLift

/-!
# A centralizing vector along a bounded conjugation ray

Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
Theorem 5.16. Take the given compact real form K, the stabilizer of the
Kähler metric of the typical fiber. The argument only uses K and its
invariant tangent metric, so it applies without reference to a particular
faithful action or fiber. The compact real form gives the adjoint splitting
used by `invarianceAndRayClass`. Bounded conjugation fixes the class of A
modulo the positive weight space. Reductivity of the Zariski closure of
the monodromy lets `reductiveFixedClassLift` lift this class to a fixed
vector. Differentiating the isotropy isometries in the same exponential
coordinates yields the required pairing.
-/

noncomputable section

open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.BoundedConjugationFixesRayClass
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

namespace ComplexFiberBundle.Algebra.LieGroups.Ray

variable {G : Type*} {E : Type*} {Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [Group Γ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- B centralizes the monodromy infinitesimally and P is its unique
p-component. In the quotient frame of G/K the pairing of A with P is
exactly the norm squared of A. -/
theorem reductiveRayCentralizerDirection (c : ExpChart G E) (K : Subgroup G)
    (compact : IsCompact (K : Set G)) (span : Spans c K) (direct : Direct c K)
    (h : TangentMetric c K V) (ρ : Γ →* G)
    (red : ReductiveLieSubgroup c (groupZariskiClosure c (Set.range ρ)))
    (A : E) (hA : A ∈ pSpace c K)
    (bounded : ∀ γ, IsCompact (closure
      ((fun t : ℝ => c.exp ((-t) • A) * ρ γ * c.exp (t • A)) '' Set.Ici (0 : ℝ)))) :
    ∃ B : E, (∀ γ, c.Ad (ρ γ) B = B) ∧ B - A ∈ positiveWeightSpace c A ∧
      ∃ P ∈ pSpace c K, B - P ∈ c.realLie K ∧
        (∀ Q ∈ pSpace c K, B - Q ∈ c.realLie K → Q = P) ∧
        inner ℝ (h.q A) (h.q P) = ‖h.q A‖ ^ 2 := by
  have hr := adjointReductive c K compact span
  have ray (γ : Γ) := invarianceAndRayClass c hr K compact A hA (ρ γ) (bounded γ)
  let N := positiveWeightSpace c A
  have stable (γ : Γ) (v : E) (hv : v ∈ N) : c.Ad (ρ γ) v ∈ N := by
    change c.Ad (ρ γ) v ∈ positiveWeightSpace c A
    rw [← (ray γ).1]
    exact ⟨v,hv,rfl⟩
  obtain ⟨B,hB,hfix⟩ := reductiveFixedClassLift c ρ red N stable A (fun γ => (ray γ).2)
  obtain ⟨P,hP,hBP,e,uniq⟩ := cartan_decomposition c K h span direct B
  refine ⟨B,hfix,hB,P,hP,hBP,uniq,?_⟩
  have hzero := positive_orthogonal c K h A hA (B-A) hB
  rw [map_sub,inner_sub_right,e,real_inner_self_eq_norm_sq] at hzero
  exact sub_eq_zero.mp hzero

end ComplexFiberBundle.Algebra.LieGroups.Ray
end
