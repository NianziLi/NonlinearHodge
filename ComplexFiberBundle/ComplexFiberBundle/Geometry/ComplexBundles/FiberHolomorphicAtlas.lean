import ComplexFiberBundle.Geometry.ComplexBundles.FiberManifold
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexJacobian

/-! # Smooth complex manifold structure of every finite-dimensional fiber -/

noncomputable section
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V) (s : S)

/-- The sliced charts of a finite-dimensional holomorphic fibration
define a smooth complex manifold. The C-infinity conclusion follows from
holomorphy of the chart changes via the multivariable Jacobian theorem. -/
theorem fiber_isManifold_of_inverseHolomorphic (hinv : k.InverseHolomorphic) :
    letI := k.fiberChartedSpace s
    IsManifold 𝓘(ℂ,V) ∞ (Fiber f s) := by
  letI := k.fiberChartedSpace s
  letI := FiniteDimensional.complete ℂ V
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i, a, hi, rfl⟩ := he
  obtain ⟨j, b, hj, rfl⟩ := he'
  let c := k.fiberChart s i a hi
  let d := k.fiberChart s j b hj
  have hD : DifferentiableOn ℂ (fun z => d (c.symm z)) (c.symm.trans d).source :=
    fun z hz => (k.sliceChange_differentiableAt s hinv i j a b hi hj hz).differentiableWithinAt
  have smooth := MultiComplexRegularity.differentiableOn_contDiffOn_complex
    (c.symm.trans d).open_source hD
  simpa [c, d, Function.comp_def, OpenPartialHomeomorph.trans_apply] using smooth

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
