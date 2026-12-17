import ComplexFiberBundle.Geometry.PeriodMaps.PeriodQuotientCharts
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! # The complex manifold of exponentiated rank-one periods -/

noncomputable section

open Topology
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℂ)
local notation "U" => (Fin k → ℂˣ)

/-- Standard coordinate embedding of the complex torus of units as an
open subset of ℂᵏ × ℂᵏ. -/
def torusCoordinates (w : U × U) : Z × Z :=
  (fun i => (w.1 i).val, fun i => (w.2 i).val)

theorem torusCoordinates_openEmbedding : IsOpenEmbedding (torusCoordinates (k := k)) := by
  let c : U → Z := fun x i => (x i).val
  have hc : IsOpenEmbedding c := by
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨Continuous.piMap fun _ => Units.continuous_val, ?_, ?_⟩
    · intro x y e
      exact funext fun i => Units.ext (congrFun e i)
    · exact IsOpenMap.piMap (fun _ => Units.isOpenEmbedding_val.isOpenMap)
        (Filter.eventually_cofinite.mpr (Set.toFinite _))
  exact hc.prodMap hc

/-- The complex structure of the quotient is induced by its exponentiated
chart. PeriodQuotientCharts checks the biholomorphic change to the local
logarithmic charts of the paper. -/
abbrev quotientChartedSpace (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    ChartedSpace (Z × Z) (Quotient (periodLattice Y X)) :=
  (quotientCoordinates_openEmbedding Y X).singletonChartedSpace

abbrev torusChartedSpace : ChartedSpace (Z × Z) (U × U) :=
  (torusCoordinates_openEmbedding (k := k)).singletonChartedSpace

theorem quotient_complexManifold (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    letI := quotientChartedSpace Y X
    IsManifold 𝓘(ℂ,Z × Z) ω (Quotient (periodLattice Y X)) :=
  (quotientCoordinates_openEmbedding Y X).isManifold_singleton

/-- The period homeomorphism and its inverse are complex-analytic for the
quotient's chart and the usual open coordinate model of the target torus. -/
theorem latticeHomeomorphUnits_biholomorphic (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    letI := quotientChartedSpace Y X
    letI := torusChartedSpace (k := k)
    ContMDiff 𝓘(ℂ,Z × Z) 𝓘(ℂ,Z × Z) ω (latticeHomeomorphUnits Y X) ∧
    ContMDiff 𝓘(ℂ,Z × Z) 𝓘(ℂ,Z × Z) ω (latticeHomeomorphUnits Y X).symm := by
  letI := quotientChartedSpace Y X
  letI := torusChartedSpace (k := k)
  constructor
  · apply ContMDiff.of_comp_isOpenEmbedding torusCoordinates_openEmbedding
    exact contMDiff_isOpenEmbedding (quotientCoordinates_openEmbedding Y X)
  · apply ContMDiff.of_comp_isOpenEmbedding (quotientCoordinates_openEmbedding Y X)
    have h : quotientCoordinates Y X ∘ (latticeHomeomorphUnits Y X).symm = torusCoordinates := by
      funext z
      change torusCoordinates ((latticeHomeomorphUnits Y X) ((latticeHomeomorphUnits Y X).symm z)) = _
      rw [Homeomorph.apply_symm_apply]
    rw [h]
    exact contMDiff_isOpenEmbedding torusCoordinates_openEmbedding

end NonlinearHodge.PaperGeometry.PeriodCoordinates
