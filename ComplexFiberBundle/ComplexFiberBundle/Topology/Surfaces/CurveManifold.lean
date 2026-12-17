import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexFiberBundle.Geometry.ComplexBundles.Curve

/-! The dimension step of Corollary 3.22 with mathlib's manifold tangent spaces.
The vertical tangent at x is the kernel of the complex differential df at x.
The input F has the tensor type from Definition 1.1. -/

open scoped Manifold

namespace NonlinearHodge.PaperGeometry

/-- The source fibers of a holomorphic curvature tensor are tangent lines
to the base. Consequently the tensor vanishes. The proof only uses the
charted spaces and the tensor type, so it applies to any such family. -/
theorem curvature_zero_on_riemann_surface
    {E X S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace S] [ChartedSpace ℂ S] (f : X → S)
    (F : (x : X) → AlternatingMap ℂ (TangentSpace 𝓘(ℂ, ℂ) (f x))
      (LinearMap.ker (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x).toLinearMap) (Fin 2)) :
    F = 0 := by
  funext x
  exact twoForm_eq_zero_on_complex_line (T := ℂ) (Module.finrank_self ℂ) (F x)

end NonlinearHodge.PaperGeometry
