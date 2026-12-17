import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalComponents
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedActualTypes
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonNormalize

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison



open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
open SmoothModel

namespace Universal
universe u

variable {S T G E Z κ η ι : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {D : Charts S (Fin 2 → ℝ) κ} {K : Charts G Z η} {k : η}
    (hg : ComplexSemisimple K k) (a : T ≃ₜ S)

/-- No restriction on the smooth bundle type is introduced when
one uses the transported atlas of the marked family. -/
theorem transported_exhaustive (P : SmoothModel.{u} E ι (markedSurface a D) K) :
    ∃! δ : Labels.{u} E ι D hg,
      SmoothIsom P.A (markedPullbackAtlas a (rep δ).A) := by
  let Q : SmoothModel.{u} E ι D K :=
    ⟨P.Total,markedPullbackAtlas a.symm P.A,by
      have h := markedPullback_principal a.symm P.pr
      rw [markedSurface_symm] at h
      exact h⟩
  have eq (δ : Labels.{u} E ι D hg) :
      SmoothIsom Q.A (rep δ).A ↔ SmoothIsom P.A (markedPullbackAtlas a (rep δ).A) := by
    have q : toModel Q.pr = pushModel a (toModel P.pr) := rfl
    refine (Model.label_iff_isom hg (toModel Q.pr) (toModel (rep δ).pr)).symm.trans ?_
    rw [q,← (markedIndexEquiv a D hg).injective.eq_iff,markedIndexEquiv_label,
      markedIndexEquiv_label,pull_pushModel]
    exact Model.label_iff_isom hg (toModel P.pr) (pullModel a (toModel (rep δ).pr))
  obtain ⟨δ,hδ,huniq⟩ := exhaustive hg Q
  exact ⟨δ,(eq δ).mp hδ,fun ε hε => huniq ε ((eq ε).mpr hε)⟩

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
