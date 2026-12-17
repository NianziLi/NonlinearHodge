
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeNormalizedCharacter
import ComplexFiberBundle.Geometry.HodgeVariation.DolbeaultSemisimple
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.BundleTypes.SmoothModel
open OrbitDefect.BundleTypes.Presentation
universe u v w u' v' w'

variable {S T G Z κ η : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {D : Charts S (Fin 2 → ℝ) κ} {K : Charts G Z η} {k : η}
    (hg : ComplexSemisimple K k)

/-- Compare smooth representatives even when their model spaces
and their chart indices live in different universes. -/
theorem classifies_unequal_atlases (P : Model.{u,v,w} D K) (Q : Model.{u',v',w'} D K) :
    Model.classOf hg P = Model.classOf hg Q ↔ SmoothIsom P.A Q.A :=
  (typeOf_eq_iff hg).trans (related_iff_smoothIsom hg P.pr Q.pr)

/-- Transporting the standard representatives exhausts arbitrary
smooth models, once each such model is put in the fixed coordinates. -/
theorem all_bundle_types (a : T ≃ₜ S)
    (P : Model.{u,v,w} (markedSurface a D) K)
    (Q : SmoothModel.{u} ((Fin 2 → ℝ) × Z) (S × G) (markedSurface a D) K)
    (hQ : SmoothIsom P.A Q.A) :
    ∃! δ : Labels.{u} ((Fin 2 → ℝ) × Z) (S × G) D hg,
      SmoothIsom P.A (markedPullbackAtlas a (rep δ).A) := by
  have eq := (classifies_unequal_atlases hg P (toModel Q.pr)).mpr hQ
  have he (δ : Labels.{u} ((Fin 2 → ℝ) × Z) (S × G) D hg) :
      SmoothIsom P.A (markedPullbackAtlas a (rep δ).A) ↔
        SmoothIsom Q.A (markedPullbackAtlas a (rep δ).A) := by
    let M := pullModel a (toModel (rep δ).pr)
    exact (classifies_unequal_atlases hg P M).symm.trans
      ((show Model.classOf hg P = Model.classOf hg M ↔
        Model.classOf hg (toModel Q.pr) = Model.classOf hg M by rw [eq]).trans
        (classifies_unequal_atlases hg _ _))
  obtain ⟨δ,hδ,hu⟩ := transported_exhaustive hg a Q
  exact ⟨δ,(he δ).mpr hδ,fun ε h => hu ε ((he ε).mp h)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
