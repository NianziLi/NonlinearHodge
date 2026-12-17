import ComplexFiberBundle.Geometry.ComplexBundles.FiberHolomorphicAtlas
import ComplexFiberBundle.Analysis.ComplexAnalysis.HolomorphicManifoldRegularity

/-! # All fibers of a holomorphic submersion -/

noncomputable section
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.Submersion

universe u
variable {E B X S : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

/-- Starting from a holomorphic submersion, one atlas gives all actual
fibers their smooth complex manifold structures in the relative dimension.
Each inclusion is holomorphic and its tangent range is precisely ker df. -/
theorem holomorphic_submersion_fibers {f : X → S}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    let V := ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ
    ∃ (U : CoverDolbeault.OpenCover X X) (k : AdaptedFrames.Atlas (E := E) (B := B) f U V),
      k.InverseHolomorphic ∧ ∀ s : S,
        letI := k.fiberChartedSpace s
        IsManifold 𝓘(ℂ,V) ∞ (AdaptedFrames.Atlas.Fiber f s) ∧
        MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,E) (fun x : AdaptedFrames.Atlas.Fiber f s => x.val) ∧
        ∀ x : AdaptedFrames.Atlas.Fiber f s,
          LinearMap.range (k.fiberInclusionDeriv s x).toLinearMap =
            TangentSequence.Vertical (E := E) (B := B) f x.val := by
  obtain ⟨U, k, hinv⟩ := holomorphic_submersion_standard_atlas hf surj
  exact ⟨U, k, hinv, fun s => ⟨k.fiber_isManifold_of_inverseHolomorphic s hinv,
    k.fiberInclusion_mdifferentiableAt s hinv, k.range_fiberInclusionDeriv s hinv⟩⟩

end NonlinearHodge.PaperGeometry.Submersion
