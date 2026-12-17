import ComplexFiberBundle.Cohomology.Sheaves.FineCoefficient
import ComplexFiberBundle.Geometry.ComplexBundles.SmoothWeights

/-! # Vanishing of first sheaf cohomology of smooth vertical Hom sections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000
open TopologicalSpace CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X] [T2Space X] [SigmaCompactSpace X]
  [TopologicalSpace S] [ChartedSpace B S] {f : X → S} {U : OpenCover X ι}
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] (k : Atlas (E := E) (B := B) f U V)

local notation "Vert" => verticalForms (E := E) (B := B) (f := f) k.smoothHomForms
local instance fineVerticalHomHasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- The sheaf of smooth sections of Hom(f*TS,ker df) on the adapted atlas
has vanishing first sheaf cohomology. Partitions are obtained from the actual
underlying real manifold, and regularity is checked on the chart matrices. -/
theorem smoothVerticalH1_vanishes (hinv : k.InverseHolomorphic) :
    Subsingleton (Sheaf.H.{u+1} (AnalyticResolution.regularSheaf
      (X := TopCat.of X) Vert k.verticalSmoothHom_local).sheaf 1) :=
  FineCoefficient.h1_vanishes_of_partitions (X := TopCat.of X) Vert k.verticalSmoothHom_local
    fun W => k.exists_verticalSmoothHom_regularPartition W hinv

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
