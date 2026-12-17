import ComplexFiberBundle.Geometry.HodgeVariation.AcrossHiggsFamilies
import ComplexFiberBundle.Geometry.HodgeVariation.RealizedBundleLabels
import ComplexFiberBundle.Geometry.HodgeVariation.SaturatedComponents
import ComplexFiberBundle.Geometry.HodgeVariation.InducedSumPlots

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
open Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G Z κ η Δ E ι α B : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : Δ → Type*} [∀ i, TopologicalSpace (V i)]


universe u

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    [T2Space S] [CompactSpace S]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : ∀ d, Atlas (V d) E S G ι)
    (c : B → α → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (e : η) (N : ComplexBase B)

/-- Even after analytic saturation, parameters in the disjoint union
are exactly those locally in one of the component quotients. -/
theorem across_saturated (hg : ComplexSemisimple H e)
    (h : ∀ d, Principal (A d) D H) (hc : SurfaceCharts D c)
    (hs : ∀ i j, SmoothIsom (A i) (A j) → i = j) :
    Saturated (across F A c H e N) =
      sumPlots (fun i => Saturated (families F (fun _ : B => A i) c H e N)) :=
  saturated_components (across_stable F A c H e N)
    (across_component_open F A c H e N hg h hc hs)

theorem across_regular (hg : ComplexSemisimple H e)
    (h : ∀ d, Principal (A d) D H) (hc : SurfaceCharts D c)
    (hs : ∀ i j, SmoothIsom (A i) (A j) → i = j) :
    inducedPlots (Saturated (across F A c H e N)) (regularInclusion F A c H e) =
      sumPlots (fun i => smoothPlots F (fun _ : B => A i) c H e N) := by
  rw [across_saturated F A c H e N hg h hc hs]
  exact sumPlots_induced _ (fun d => inclusion F (fun _ : B => A d) c H e)

open SmoothModel

/-- Canonical indexing by actual smooth types represented in the chosen
coordinate convention. No separation or exhaustivity assumption is
placed on an externally supplied list. -/
theorem principalComponents (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type*) (hg : ComplexSemisimple H e) (hc : SurfaceCharts D c) :
    let A := fun δ : Labels.{u} E ι D hg => (rep δ).A
    (∀ P : SmoothModel.{u} E ι D H, ∃! δ, SmoothIsom P.A (A δ)) ∧
    (∀ δ, PlotOpen (across F A c H e N) {z | z.1 = δ}) ∧
    Saturated (across F A c H e N) =
      sumPlots (fun i => Saturated (families F (fun _ : B => A i) c H e N)) ∧
    inducedPlots (Saturated (across F A c H e N)) (regularInclusion F A c H e) =
      sumPlots (fun i => smoothPlots F (fun _ : B => A i) c H e N) := by
  intro R
  have h : ∀ δ, Principal (R δ) D H := fun δ => (rep δ).pr
  exact ⟨exhaustive hg,across_component_open F R c H e N hg h hc separated,
    across_saturated F R c H e N hg h hc separated,
    across_regular F R c H e N hg h hc separated⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
