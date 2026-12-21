import NonlinearBKNMorphism.Analysis.ComplexAnalysis.HolomorphicManifoldRegularity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # The underlying smooth manifold and holomorphic parametrizations -/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.Submersion

variable {E X A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
  [FiniteDimensional ℂ A]

/-- Complex differentiability of the atlas transitions yields a C∞ real
manifold in the same charts. -/
theorem underlyingRealManifold : IsManifold 𝓘(ℝ,E) ∞ X := by
  letI := FiniteDimensional.complete ℂ E
  apply isManifold_of_contDiffOn
  intro a b ha hb
  let c := a.symm.trans b
  have d : c.MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) :=
    (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ,E)) ha).symm.trans
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ,E)) hb)
  have r := MultiComplexRegularity.differentiableOn_contDiffOn_complex c.open_source
    (mdifferentiableOn_iff_differentiableOn.mp d.1)
  simpa [c, mfld_simps] using r.restrict_scalars ℝ

/-- A parametrization holomorphic on an open coordinate domain is real
smooth at every interior point. -/
theorem smoothAt_of_holomorphicCoordinate {W : Set A} (oW : IsOpen W)
    {g : A → X} (dg : ∀ y ∈ W, MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,E) g y)
    (x : A) (hx : x ∈ W) : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,E) ∞ g x := by
  letI := FiniteDimensional.complete ℂ E
  let b := chartAt E (g x)
  have c := (dg x hx).continuousAt
  have hb : ∀ᶠ y in 𝓝 x, g y ∈ b.source := c (b.open_source.mem_nhds (mem_chart_source E (g x)))
  have D : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (b ∘ g) y := by
    filter_upwards [oW.mem_nhds hx, hb] with y hy hby
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,E)) (g x)).mdifferentiableAt hby).comp y (dg y hy))
  have r := MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt D
  apply contMDiffAt_iff.mpr
  exact ⟨c, by simpa [b, mfld_simps] using r.contDiffWithinAt (s := range 𝓘(ℝ,A))⟩

end NonlinearHodge.PaperGeometry.Submersion
