import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedLieAtlas
import ComplexFiberBundle.Geometry.Mabuchi.SmallAutomorphismsYieldGroupFlow

noncomputable section
open Filter Set Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- A smooth complex atlas in finite dimension is already analytic. -/
theorem analyticAtlas (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y] : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  have h := ((contDiffGroupoid ∞ 𝓘(ℂ,Coord n)).compatible he hf).1
  change ContDiffOn ℂ ∞ (e.symm.trans f)
    ((e.symm.trans f).source ∩ Set.range (@id (Coord n))) at h
  change ContDiffOn ℂ ⊤ (e.symm.trans f)
    ((e.symm.trans f).source ∩ Set.range (@id (Coord n)))
  rw [Set.range_id,inter_univ] at h ⊢
  exact (analyticMulti (e.symm.trans f).open_source (h.differentiableOn (by simp))).contDiffOn
    (e.symm.trans f).open_source.uniqueDiffOn

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- No group presentation is needed among the input data to the
polarized orbit statement. The extra conclusions remember all components
of the automorphism group before passage to its identity component. -/
theorem polarizedPresentation {ι : Type*} (L : LineAtlas n Y ι) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
      (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier)
      (A : PolarizedAction L (complexFrame G))
      (e : G.carrier ≃* polarizedGroup L),
        IsHomeomorph e ∧ ∀ g, A.act g = (e g).val := by
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas n Y
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  exact polarizedGroupPresentation L

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
