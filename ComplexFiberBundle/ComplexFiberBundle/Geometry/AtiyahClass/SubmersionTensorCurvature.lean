import ComplexFiberBundle.Geometry.AtiyahClass.SubmersionAtiyahClass
import ComplexFiberBundle.Geometry.AtiyahClass.IntrinsicTensorComparison

/-! # The submersion Atiyah class in the holomorphic sheaf tensor product -/

noncomputable section
open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Submersion
open CoverDolbeault

universe u
variable {E B X S : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  {f : X → S} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))

local instance submersionTensorHasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- A(X) in the cohomology of the sheaf tensor over the holomorphic functions of X. -/
def tensorAtiyahClass :=
  letI := NormedSpace.restrictScalars ℝ ℂ B
  (submersionAtlas hf surj).toIntrinsicTensorH1 (submersionAtlas_inverseHolomorphic hf surj)
    (atiyahClass hf surj)

/-- Interpret a locally exact exterior curvature class in the fixed intrinsic
coefficient sheaf of the submersion by canonical change of frame and contraction. -/
def inSubmersionTensorH1 {ι : Type u} {W : OpenCover X ι}
    (k : AdaptedFrames.Atlas (E := E) (B := B) f W (RelativeModel E B))
    (hk : k.InverseHolomorphic) :=
  letI := NormedSpace.restrictScalars ℝ ℂ B
  fun a => (submersionAtlas hf surj).toIntrinsicTensorH1 (submersionAtlas_inverseHolomorphic hf surj)
    (k.transportTensorClass (submersionAtlas hf surj) hk (submersionAtlas_inverseHolomorphic hf surj) a)

/-- Theorem 3.5. Both classes belong to the cohomology of the sheafified
tensor product. The left side depends only on the holomorphic submersion.
The right side uses the two actual exterior Dolbeault operators on an
arbitrary adapted atlas. Relative holomorphicity identifies the same form
with the mixed curvature and forces the Kodaira–Spencer maps to vanish. -/
theorem theorem_3_5 {ι : Type u} {W : OpenCover X ι}
    (k : AdaptedFrames.Atlas (E := E) (B := B) f W (RelativeModel E B)) (hk : k.InverseHolomorphic) :
    letI := NormedSpace.restrictScalars ℝ ℂ B
    let C := k.exteriorCalculus hk
    let h := k.chartImageAnalysis C rfl rfl
    ∀ n : C.PureConnection,
      k.exteriorDbar hk ⊤ (C.curvature n).val = 0 ∧
      tensorAtiyahClass hf surj = inSubmersionTensorH1 hf surj k hk (C.curvatureClassViaImage h n) ∧
      (∀ rel : C.RelativelyHolomorphic n,
        (∀ s : S, C.fiberKodairaSpencer s = 0) ∧
        C.curvature n = C.mixedRepresentative n rel ∧
        tensorAtiyahClass hf surj = inSubmersionTensorH1 hf surj k hk
          (C.tensorClassOf h (C.mixedRepresentative n rel) (C.mixed_locallyExact n rel))) := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  dsimp only
  intro n
  let C := k.exteriorCalculus hk
  let h := k.chartImageAnalysis C rfl rfl
  have eq : tensorAtiyahClass hf surj =
      inSubmersionTensorH1 hf surj k hk (C.curvatureClassViaImage h n) :=
    congrArg ((submersionAtlas hf surj).toIntrinsicTensorH1
      (submersionAtlas_inverseHolomorphic hf surj)) (atiyahClass_eq_exteriorCurvature hf surj k hk n)
  refine ⟨(C.curvature n).property, eq, fun rel => ⟨?_,?_,?_⟩⟩
  · exact fun s => C.fiberKodairaSpencer_eq_zero s h.smoothMatrix n rel
  · exact (C.mixedRepresentative_eq_curvature n rel).symm
  · exact eq.trans (congrArg (inSubmersionTensorH1 hf surj k hk)
      ((C.theorem_3_5_image h n).symm.trans (C.theorem_3_5_mixed_image h n rel)))

/-- The curvature computed in the adapted charts of the given submersion
represents its Atiyah class in the same sheaf tensor. The adapted atlas,
its Dolbeault operator, and the class comparison are constructed from
holomorphicity and surjectivity of the differential. -/
theorem theorem_3_5_of_submersion :
    letI := NormedSpace.restrictScalars ℝ ℂ B
    let k := submersionAtlas hf surj
    let hk := submersionAtlas_inverseHolomorphic hf surj
    let C := k.exteriorCalculus hk
    let h := k.chartImageAnalysis C rfl rfl
    ∀ n : C.PureConnection,
      k.exteriorDbar hk ⊤ (C.curvature n).val = 0 ∧
      tensorAtiyahClass hf surj = k.toIntrinsicTensorH1 hk (C.curvatureClassViaImage h n) ∧
      (∀ rel : C.RelativelyHolomorphic n,
        (∀ s : S, C.fiberKodairaSpencer s = 0) ∧
        C.curvature n = C.mixedRepresentative n rel ∧
        tensorAtiyahClass hf surj = k.toIntrinsicTensorH1 hk
          (C.tensorClassOf h (C.mixedRepresentative n rel) (C.mixed_locallyExact n rel))) := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  dsimp only
  intro n
  let k := submersionAtlas hf surj
  let hk := submersionAtlas_inverseHolomorphic hf surj
  let C := k.exteriorCalculus hk
  let h := k.chartImageAnalysis C rfl rfl
  have eq : tensorAtiyahClass hf surj = k.toIntrinsicTensorH1 hk (C.extensionClass) :=
    congrArg (k.toIntrinsicTensorH1 hk)
      (AdaptedFrames.Atlas.atlasAtiyahClass_eq_extensionClass C)
  refine ⟨(C.curvature n).property, eq.trans (congrArg _ (C.theorem_3_5_image h n)), ?_⟩
  intro rel
  exact ⟨fun s => C.fiberKodairaSpencer_eq_zero s h.smoothMatrix n rel,
    (C.mixedRepresentative_eq_curvature n rel).symm,
    eq.trans (congrArg _ (C.theorem_3_5_mixed_image h n rel))⟩

end NonlinearHodge.PaperGeometry.Submersion
