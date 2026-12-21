import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdjointMonodromy
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.PolynomialAdjoint
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.PolynomialFixedLift
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FixedClasses
import NonlinearBKNMorphism.Algebra.LieTheory.CartanExponentialImmersion

noncomputable section
open scoped Manifold ContDiff
open ComplexFiberBundle.Algebra.LieGroups FixedClassLift
open ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A quotient class fixed by a reductive representation has an invariant
representative in every finite-dimensional regular representation of its
target. No density in the target is required. -/
theorem regularMonodromyLift {R : ReductiveGroup} {Γ : Type*} [Group Γ] (ρ : Γ →* R.Points)
    (red : R.ReductiveRep ρ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (T : R.Points →* Module.End ℂ V) (ht : Regular T)
    (N : Submodule ℂ V) (stable : ∀ γ, ∀ w ∈ N, T (ρ γ) w ∈ N)
    (v : V) (fixed : ∀ γ, T (ρ γ) v - v ∈ N) :
    ∃ w, w - v ∈ N ∧ ∀ γ, T (ρ γ) w = w := by
  let H := algebraicImage ρ red
  let i := algebraicInclusion ρ red
  have hs (g : H.Points) (w : V) (hw : w ∈ N) : T (i g) w ∈ N := by
    simpa only [sub_zero] using equationOnImage ρ red T ht N w 0
      (fun γ => by rw [sub_zero]; exact stable γ w hw) g
  obtain ⟨w,hv,hw⟩ := regular_fixed_lift (R := H) (T.comp i)
    (regularOnImage ρ red T ht) v N hs (equationOnImage ρ red T ht N v v fixed)
  refine ⟨w,hv,fun γ => ?_⟩
  obtain ⟨g,hg⟩ := inAlgebraicImage ρ red γ
  rw [← hg]
  exact hw g

/-- The matrix definition of reductive monodromy in Definition 5.20
supplies the fixed representatives in the Cartan exponential chart
used by the harmonic metric argument. -/
theorem AnalyticPresentation.adjointFixedClasses {R : ReductiveGroup}
    (p : R.AnalyticPresentation) [ConnectedSpace p.G.carrier]
    (hG : IsComplexReductive p.G.model p.G.carrier)
    {Γ : Type*} [Group Γ] (ρ : Γ →* R.Points) (red : R.ReductiveRep ρ) :
    FixedClasses (cartanExpChart hG).choose (p.e.toMonoidHom.comp ρ) := by
  let c := (cartanExpChart hG).choose
  exact regularMonodromyLift ρ red (p.adjointAction c)
    (p.polynomialAdjoint c (cartanExpChart hG).choose_spec.2.2)

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
end
