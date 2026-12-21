import NonlinearBKNMorphism.Geometry.Subfibrations.CompleteKahler
import NonlinearBKNMorphism.Geometry.Correspondence.HermitianExistence
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Kähler forms on compact Riemann surfaces

In real dimension two the exterior derivative of a smooth two-form
vanishes. It suffices to check the coordinate plots. The intrinsic
distance of any Hermitian form on a connected compact curve is complete.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection
open Subfibrations Bochner
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    {Ω : TwoForm ℂ M}

/-- Vanishing is checked in real dimension two and then transferred
to plots of arbitrary dimension. -/
theorem curve_closed (hs : SmoothTwo Ω) : ClosedTwo Ω := by
  let _ := Graphs.realBaseSmooth ℂ M
  rw [← closedPowerOn_one_iff]
  apply (closedPowerOn_iff_charts hs 1).mpr
  intro s y _
  let α := extDeriv (powerPlot Ω 1 (chartAt ℂ s).symm) y
  apply ContinuousAlternatingMap.ext
  intro f
  exact α.toAlternatingMap.map_linearDependent f (fun h => by
    have hi := h.fintype_card_le_finrank
    norm_num [Complex.finrank_real_complex] at hi)

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem complete_curve (h : Hermitian (baseComplex ℂ M) Ω) :
    IsCompleteKahler Ω := by
  let _ := complexAtlasSmooth ℂ M
  let _ := realAtlasOfComplex ℂ M
  have g : Hermitian (complexJ ℂ M) Ω := h
  refine ⟨curve_closed h.1, g, ?_⟩
  rw [g.complete_iff]
  let _ := g.metricSpace (continuous_complexJ ℂ M)
  infer_instance

/-- A complete Kähler form and the closed power used by the
multisection theorem, chosen from the atlas of the curve. -/
theorem curve_kahler (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) 1 M] [T2Space M] [CompactSpace M] [PreconnectedSpace M] :
    ∃ Ω : TwoForm ℂ M, Hermitian (baseComplex ℂ M) Ω ∧ IsCompleteKahler Ω ∧
      ClosedPowerOn Ω (Module.finrank ℂ ℂ - 1) := by
  obtain ⟨Ω,hΩ,hc⟩ := exists_curve_semiKahler ℂ M (by simp)
  exact ⟨Ω,hΩ,complete_curve hΩ,hc⟩

/-- The form from Lemma 5.3 may be chosen to dominate the pullback of
any specified Hermitian metric on the target curve. -/
theorem dominating_curve_kahler {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [CompactSpace S] [PreconnectedSpace S]
    {π : M → S} (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hf : LocallySemiFinite π)
    {ΩS : TwoForm ℂ S} (hS : Hermitian (baseComplex ℂ S) ΩS) :
    ∃ Ω : TwoForm ℂ M, Hermitian (baseComplex ℂ M) Ω ∧ IsCompleteKahler Ω ∧
      ClosedPowerOn Ω (Module.finrank ℂ ℂ - 1) ∧
      ∀ z, diagonal (baseComplex ℂ M) (pullTwo ℂ π ΩS) z ≤ diagonal (baseComplex ℂ M) Ω z := by
  obtain ⟨Ω,hΩ,dom⟩ := complete_kahler_of_locallySemiFinite hπ hf (complete_curve hS)
  obtain ⟨h,_⟩ := hΩ.2
  exact ⟨Ω,h,hΩ,closedPowerOn_of_closed h.1 hΩ.1 _,dom⟩

end NonlinearBKNMorphism.Subexamples.MultiSection
