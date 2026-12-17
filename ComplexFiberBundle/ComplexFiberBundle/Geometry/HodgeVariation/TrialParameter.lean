import ComplexFiberBundle.Geometry.HodgeVariation.NormalizeRegularTrial

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff Classical
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open SurfaceMarking.MarkedSeparation
open DiskMotion DiskMotion.LocalDirections

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ σ : Type} {D : CurveDisks X ι}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {T : Type*} [TopologicalSpace T] [ChartedSpace W T]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace K Y]
  {p : Y → T} [∀ z, ChartedSpace ℂ (Fiber p z)] {t : T}
  {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}
  {Λ : Type*} {V : Λ → Set X}
  {M : Cover D B κ}

namespace DiskMotion.Cover.Embeddings

variable (E : M.Embeddings)

def castBase (b : B) : E.base := if h : b ∈ E.V then ⟨b,h⟩ else E.origin

omit [FiniteDimensional ℂ B] in
theorem castBase_zero : E.castBase 0 = E.origin := by
  rw [castBase,dite_eq_left E.zero]
  rfl

omit [FiniteDimensional ℂ B] in
theorem castBase_val {b : B} (hb : b ∈ E.V) : (E.castBase b).val = b := by
  rw [castBase,dite_eq_left hb]

omit [FiniteDimensional ℂ A] in
theorem castBase_hol (U : OpenPartialHomeomorph T A) (h₀ : U t = 0)
    (hu : ∀ᶠ a in 𝓝 t, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,A) 1 U a)
    (s : A → B) (hs : s 0 = 0) (ha : AnalyticAt ℂ s 0) :
    ∀ᶠ a in 𝓝 t, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,B) 1 (E.castBase ∘ s ∘ U) a ∧ s (U a) ∈ E.V := by
  let _ : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  have he : AnalyticAt ℂ s (U t) := h₀.symm ▸ ha
  have hv : s (U t) ∈ E.V := by rw [h₀,hs]; exact E.zero
  have h : ∀ᶠ a in 𝓝 t, s (U a) ∈ E.V :=
    hu.self_of_nhds.continuousAt.eventually (he.continuousAt.eventually (E.op.eventually_mem hv))
  filter_upwards [h.eventually_nhds,hu,
    hu.self_of_nhds.continuousAt.eventually he.eventually_analyticAt] with a h' hua ha'
  refine ⟨?_,h'.self_of_nhds⟩
  have hc : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) ∞ E.castBase (s (U a)) := by
    apply (ContMDiffAt.subtypeVal_comp_iff E.base E.castBase _).mp
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [E.op.eventually_mem h'.self_of_nhds] with b hb
    exact E.castBase_val hb
  exact (hc.of_le (by simp)).comp a ((contMDiffAt_iff_contDiffAt.mpr ha'.contDiffAt).comp a hua)

end DiskMotion.Cover.Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
