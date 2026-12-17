import ComplexFiberBundle.Geometry.AtiyahClass.FullDolbeaultComparison
import ComplexFiberBundle.Geometry.AtiyahClass.CurvatureTransgression

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Submersion
open scoped Manifold

namespace NzLean.ComplexGeometry

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

universe u

/-- Li–Sheng, Proposition 2.27. The curvature is characterized by the actual
two horizontal lifts and the signed KS and A₁ blocks. Its exterior Dolbeault
derivative vanishes. Changing the connection changes the form by the derivative
of the difference of the splittings, preserving both its Dolbeault class and
its image in the intrinsic tensor sheaf cohomology. In the relatively holomorphic
case the antiholomorphic-first coefficient is the base derivative of Γ.
Separation and σ-compactness enter only in constructing a connection. -/
theorem proposition227
    {E B X S : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    {f : X → S} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    letI := NormedSpace.restrictScalars ℝ ℂ B
    let k := submersionAtlas hf surj
    let hk := submersionAtlas_inverseHolomorphic hf surj
    let C := k.exteriorCalculus hk
    (∀ [T2Space X] [SigmaCompactSpace X], Nonempty C.PureConnection) ∧
    ∀ n : C.PureConnection,
      C.presentation.IsCurvature n.oneZero (C.slope n) (C.curvature n) ∧
      k.exteriorDbar hk ⊤ (C.curvature n).val = 0 ∧
      (∀ m : C.PureConnection,
        C.dbar.d0 ⊤ (C.presentation.connectionDifference n.oneZero m.oneZero) =
          (C.curvature m).val - (C.curvature n).val ∧
        GlobalDolbeault.classOf C.dbar (C.curvature n) =
          GlobalDolbeault.classOf C.dbar (C.curvature m) ∧
        k.toIntrinsicTensorH1 hk (k.exteriorDolbeaultTensorClass hk
          (GlobalDolbeault.classOf C.dbar (C.curvature n))) =
        k.toIntrinsicTensorH1 hk (k.exteriorDolbeaultTensorClass hk
          (GlobalDolbeault.classOf C.dbar (C.curvature m)))) ∧
      ∀ rel : C.RelativelyHolomorphic n,
        C.curvature n = C.mixedRepresentative n rel ∧
        ∀ i x a v, k.frames.form i x a v ((C.curvature n).val.val ⟨x.val, trivial⟩) =
          C.canonicalMixedCoefficient n i x a v.1 := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  dsimp only
  let k := submersionAtlas hf surj
  let hk := submersionAtlas_inverseHolomorphic hf surj
  let C := k.exteriorCalculus hk
  constructor
  · intro _ _
    letI := NormedSpace.restrictScalars ℝ ℂ E
    exact k.exists_pureConnection C rfl
  intro n
  have comparison := theorem_3_5_fullDolbeault hf surj n
  have rule := k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients
  refine ⟨C.presentation.curvatureForm_spec n.oneZero (C.slope n) rule, comparison.1, ?_, ?_⟩
  · intro m
    exact ⟨C.presentation.curvature_transgression n.oneZero m.oneZero (C.slope n) (C.slope m) rule,
      C.presentation.globalCurvatureClass_independent n.oneZero m.oneZero (C.slope n) (C.slope m) rule,
      comparison.2.1.symm.trans (theorem_3_5_fullDolbeault hf surj m).2.1⟩
  · intro rel
    exact ⟨(comparison.2.2 rel).2.1, C.curvature_component_of_relative n rel⟩

end NzLean.ComplexGeometry
