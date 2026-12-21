import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Differentiability of operator-valued functions from their columns -/

noncomputable section
namespace NonlinearHodge.PaperGeometry

variable {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 E]

theorem differentiableAt_of_columns {A : X → E →L[𝕜] F} {x : X}
    (h : ∀ w : E, DifferentiableAt 𝕜 (fun y => A y w) x) :
    DifferentiableAt 𝕜 A x := by
  classical
  let e := Module.finBasis 𝕜 E
  let L := fun i => ContinuousLinearMap.smulRightL 𝕜 E F
    (LinearMap.toContinuousLinearMap (e.coord i))
  have eq : A = fun y => ∑ i, L i (A y (e i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro w
    simp only [sum_apply]
    change A y w = ∑ i, e.repr w i • A y (e i)
    simpa only [map_sum, map_smul] using (congrArg (A y) (e.sum_repr w)).symm
  rw [eq]
  exact DifferentiableAt.fun_sum (fun i _ => (L i).differentiableAt.comp x (h (e i)))

end NonlinearHodge.PaperGeometry
