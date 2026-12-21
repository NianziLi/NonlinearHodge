import NonlinearBKNMorphism.Geometry.Correspondence.CompactConjugation
import NonlinearBKNMorphism.Geometry.Correspondence.PureGaugeFlat

/-!
# The displacement of a compact reduction in two presentations

The difference between the conjugate and the original logarithmic
derivative is minus twice the imaginary projection. It suffices to
identify the two real summands on velocities of the compact subgroup.
-/

noncomputable section
open scoped Manifold ContDiff Topology
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.CompactConjugation

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    {T : Submodule ℝ E} (h : CompactConjugation T)

theorem displacement (F : E →L[ℂ] D) (J : D →L[ℝ] D)
    (hJ : ∀ x ∈ T, ∀ y ∈ T, J (F x + Complex.I • F y) = Complex.I • F y)
    (v : E) :
    F (h.realLinear v - v) = (-2 : ℂ) • J (F v) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h.split v
  have h₁ : h.realLinear x = x := h.fixed hx
  have h₂ : h.realLinear y = y := h.fixed hy
  rw [map_add h.realLinear,h.apply_I,h₁,h₂,map_sub,map_add,map_neg,map_smul,
    map_add,map_smul,hJ x hx y hy,neg_smul,two_smul]
  abel

end NonlinearBKNMorphism.Graphs.Hamiltonian.CompactConjugation

namespace NonlinearBKNMorphism.Coupling.Associated

open Global

variable {G E B : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Left translations of the base chart introduce no tangent factor. -/
theorem gaugeForm_shift {g : B → G} (o s : B)
    (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g (o + s)) (a : B) :
    gaugeForm E (fun t => g (o + t)) s a = gaugeForm E g (o + s) a := by
  have ht : HasFDerivAt (fun t : B => o + t) (ContinuousLinearMap.id ℝ B) s :=
    (hasFDerivAt_id _).const_add _
  have he := mfderiv_comp s (f := fun t : B => o + t) hg ht.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,ht.fderiv] at he
  rw [gaugeForm_apply,gaugeForm_apply]
  exact congrArg _ (DFunLike.congr_fun he a)

end NonlinearBKNMorphism.Coupling.Associated
