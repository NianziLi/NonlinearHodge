import NonlinearBKNMorphism.Geometry.Correspondence.MomentMinimum
import NonlinearBKNMorphism.Geometry.Correspondence.NoLocalMinimum
import NonlinearBKNMorphism.Geometry.Correspondence.LowerLinkRegular
import NonlinearBKNMorphism.Geometry.Correspondence.PrimitiveManifold

/-!
# Continuation in Hamiltonian charts

The two local tests are stated for arbitrary coordinate neighborhoods.
In particular one can use the original coordinates at a regular point and
a chart centered by compact group averaging at a zero of the generator.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy
open Filter Set
open scoped Topology Manifold ContDiff

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {x : X} {f : X → ℝ}

private theorem lower_of_chart (e : OpenPartialHomeomorph X E) (hx : x ∈ e.source)
    (hl : LowerLink (f ∘ e.symm) (e x))
    (hn : ∀ᶠ y in 𝓝 (e x), ¬ IsLocalMin (f ∘ e.symm) y) :
    BottomOrLower E f x := by
  refine Or.inr ⟨hl.of_chart e hx,?_⟩
  filter_upwards [e.open_source.eventually_mem hx,(e.continuousAt hx).eventually hn] with y hy h
  exact fun hm => h ((minima_of_chart f e hy).mp hm)

theorem bottom_of_regular (e : OpenPartialHomeomorph X E) (hx : x ∈ e.source)
    (hf : ContDiffAt ℝ 1 (f ∘ e.symm) (e x)) (hd : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0) :
    BottomOrLower E f x :=
  lower_of_chart e hx (lowerLink_of_regular hf hd) (no_local_min_of_regular hf hd)

theorem bottom_of_linear [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph X E) (hx : x ∈ e.source) (he : e x = 0)
    (hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e.symm (e x))
    {A : E →L[ℂ] E} {Ω : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : LinearMoment (f ∘ e.symm) A Ω) : BottomOrLower E f x := by
  rcases h.alternative with hp | ⟨v,hneg⟩
  · obtain ⟨hb,hk⟩ := h.bottom hp
    refine Or.inl ⟨(minima_of_chart f e hx).mpr (he.symm ▸ hb),e,hx,hi,
      LinearMap.ker (A.restrictScalars ℝ).toLinearMap,?_⟩
    have ht : Tendsto e (𝓝 x) (𝓝 0) := he ▸ (e.continuousAt hx).tendsto
    filter_upwards [e.open_source.eventually_mem hx,ht.eventually hk]
      with y hy hh
    exact (minima_of_chart f e hy).trans hh
  · apply lower_of_chart e hx
    · rw [he]
      exact lowerLink_of_negative_line h.smooth h.critical v hneg
    · rw [he]
      apply no_local_min h.smooth v
      simpa only [one_smul] using hneg 1 one_ne_zero

open Coupling.Global

theorem exact_of_levels [IsManifold 𝓘(ℝ,E) ∞ X] [CompactSpace X] [T2Space X]
    {η : X → E →L[ℝ] ℝ} (hη : Primitive.ClosedOne η)
    (hf : Continuous f) (h : ∀ x, BottomOrLower E f x)
    (hz : ∀ x ∈ minima f, η x = 0) :
    ∃ G : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G ∧
      (∀ x, D E ℝ G x = η x) ∧ ∀ x ∈ minima f, G x = 0 :=
  hη.exact hf (minima_closed h) (good_levels h) hz
    (Primitive.localPaths_of_coordinates (minima_chart h))

end NonlinearBKNMorphism.ProjectiveMonodromy
