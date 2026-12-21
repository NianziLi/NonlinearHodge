import NonlinearBKNMorphism.Examples.Subfibrations.HiggsComparisonGlobal
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsScalarSystem

/-!
# Example 4.22 and its remaining scalar existence problem

The uniqueness, splitting and non-preservation results are independent
of a correspondence theorem. The existence of a solution is equivalent
to solvability of the two scalar line equations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Arrow

open Complex Matrix
open scoped Matrix ComplexConjugate ContDiff

variable {S ι : Type*} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    {E : Bundle S ι} (u : E.Arrow)

theorem scalar_of_harmonic (h : E.Split) (hu : u.Nonzero) {H : Field ι}
    (hh : E.Harmonic u.θ H) : u.ScalarSolution (summand H 0) (summand H 1) := by
  have hd := u.diagonal_of_harmonic h hu hh
  obtain ⟨hm,A,P,he⟩ := hh
  exact ⟨line_metric h hm 0,line_metric h hm 1,fun _ _ hz => scalar_equations hm hd he hz⟩

theorem harmonic_exists_iff_scalar (h : E.Split) (hu : u.Nonzero) :
    (∃ H, E.Harmonic u.θ H) ↔ ∃ a b, u.ScalarSolution a b := by
  constructor
  · rintro ⟨H,hh⟩
    exact ⟨_,_,u.scalar_of_harmonic h hu hh⟩
  · rintro ⟨a,b,hs⟩
    exact ⟨_,u.harmonic_of_scalar a b h hs⟩

/-- All conclusions of Example 4.22 from the scalar existence input.
The equality of the total degree to zero enters the slope computation. -/
theorem example_of_scalar (h : E.Split) (hu : u.Nonzero) (degree : Family S ι → ℤ)
    (hd : degree E.first < degree E.second) (h₀ : degree E.first + degree E.second = 0)
    (hs : ∃ a b, u.ScalarSolution a b) :
    E.Higgs u.θ ∧ E.Stable degree 0 u.θ ∧ E.Line E.first ∧ E.Invariant u.θ E.first ∧
    ∃ H A P, E.Metric H ∧ E.Equations u.θ H A P ∧
      (∀ K, E.Harmonic u.θ K → E.Proportional H K) ∧ Diagonal E H ∧
      LineMetric E 0 (summand H 0) ∧ LineMetric E 1 (summand H 1) ∧
      (∀ i z, z ∈ (E.e i).target →
        curvature (summand H 0 i) z + u.φ i z * u.adj H i z = 0 ∧
        curvature (summand H 1 i) z - u.adj H i z * u.φ i z = 0) ∧
      ¬ E.Invariant P E.first ∧ ¬ E.Flat u.θ A P E.first := by
  have stable := u.stable h hu degree hd
  rw [h₀] at stable
  obtain ⟨H,hh⟩ := (u.harmonic_exists_iff_scalar h hu).mpr hs
  have unique : ∀ K, E.Harmonic u.θ K → E.Proportional H K :=
    fun _ => u.proportional h hu hh
  have diag := u.diagonal_of_harmonic h hu hh
  obtain ⟨hm,A,P,he⟩ := hh
  exact ⟨u.higgs h,stable,h.axis_line 1,u.first_invariant,H,A,P,hm,he,unique,diag,
    line_metric h hm 0,line_metric h hm 1,fun _ _ hz => scalar_equations hm diag he hz,
    u.not_flat_of_positive hu A hm.positive he.adjoint⟩

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Arrow
