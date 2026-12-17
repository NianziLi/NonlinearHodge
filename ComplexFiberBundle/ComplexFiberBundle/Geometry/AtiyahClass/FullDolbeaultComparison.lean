import ComplexFiberBundle.Cohomology.Dolbeault.SubmersionDolbeaultResolution
import ComplexFiberBundle.Cohomology.Sheaves.FineVerticalHom
import ComplexFiberBundle.Geometry.AtiyahClass.SubmersionTensorCurvature

/-! # Theorem 3.5 in the full Dolbeault cohomology of the submersion -/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault
universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V)

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

local instance : ∀ x : X, FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B) (f x)) :=
  fun _ => (inferInstance : FiniteDimensional ℂ B)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The comparison from the quotient of all global closed forms by
global Dolbeault derivatives to the tensor-coefficient sheaf group. -/
def exteriorDolbeaultTensorClass (hinv : k.InverseHolomorphic)
    (c : GlobalDolbeault.H1 (k.exteriorCalculus hinv).dbar) :
    Sheaf.H.{u+1} k.holomorphicSequence.tensorCoefficient.sheaf 1 :=
  let C := k.exteriorCalculus hinv
  k.holomorphicSequence.toTensorH1 (Theorem35.analyticSheafClass C.presentation
    k.holomorphicSequence k.regularPrecomposition
    ((k.exteriorLocalAnalysis hinv).resolution C) c)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The curvature class in the full exterior Dolbeault complex
represents the tangent-extension class. -/
theorem extension_eq_exteriorDolbeault (hinv : k.InverseHolomorphic)
    (n : (k.exteriorCalculus hinv).PureConnection) :
    (k.exteriorCalculus hinv).extensionClass = k.exteriorDolbeaultTensorClass hinv
      (GlobalDolbeault.classOf (k.exteriorCalculus hinv).dbar ((k.exteriorCalculus hinv).curvature n)) :=
  (k.exteriorCalculus hinv).extension_eq_curvature (k.exteriorLocalAnalysis hinv) n

variable [IsManifold 𝓘(ℂ,E) 1 X] [FiniteDimensional ℂ E] [T2Space X] [SigmaCompactSpace X]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The full degree-one Dolbeault comparison is bijective by fineness
of the smooth coefficient sheaf. -/
theorem exteriorDolbeaultTensorClass_bijective (hinv : k.InverseHolomorphic) :
    Function.Bijective (k.exteriorDolbeaultTensorClass hinv) := by
  let C := k.exteriorCalculus hinv
  let h := (k.exteriorLocalAnalysis hinv).resolution C
  have fine := k.smoothVerticalH1_vanishes hinv
  have comparison := Theorem35.analyticSheafClass_bijective C.presentation
    k.holomorphicSequence k.regularPrecomposition h fine
  exact k.holomorphicSequence.toTensorH1.bijective.comp comparison

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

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

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Theorem 3.5 for the given holomorphic submersion. In the
intrinsic tensor-coefficient sheaf cohomology, the class of its
holomorphic tangent sequence is the image of the closed curvature
tensor under the full Dolbeault comparison. -/
theorem tensorAtiyahClass_eq_dolbeault_curvature :
    letI := NormedSpace.restrictScalars ℝ ℂ B
    let k := submersionAtlas hf surj
    let hk := submersionAtlas_inverseHolomorphic hf surj
    let C := k.exteriorCalculus hk
    ∀ n : C.PureConnection,
      tensorAtiyahClass hf surj = k.toIntrinsicTensorH1 hk
        (k.exteriorDolbeaultTensorClass hk (GlobalDolbeault.classOf C.dbar (C.curvature n))) := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  dsimp only
  intro n
  let k := submersionAtlas hf surj
  let hk := submersionAtlas_inverseHolomorphic hf surj
  let C := k.exteriorCalculus hk
  change k.toIntrinsicTensorH1 hk (k.atlasAtiyahClass hk) =
    k.toIntrinsicTensorH1 hk
      (k.exteriorDolbeaultTensorClass hk (GlobalDolbeault.classOf C.dbar (C.curvature n)))
  rw [AdaptedFrames.Atlas.atlasAtiyahClass_eq_extensionClass C,
    k.extension_eq_exteriorDolbeault hk n]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Theorem 3.5 and its relative clause with the full degree-one
Dolbeault comparison. -/
theorem theorem_3_5_fullDolbeault :
    letI := NormedSpace.restrictScalars ℝ ℂ B
    let k := submersionAtlas hf surj
    let hk := submersionAtlas_inverseHolomorphic hf surj
    let C := k.exteriorCalculus hk
    ∀ n : C.PureConnection,
      k.exteriorDbar hk ⊤ (C.curvature n).val = 0 ∧
      tensorAtiyahClass hf surj = k.toIntrinsicTensorH1 hk
        (k.exteriorDolbeaultTensorClass hk (GlobalDolbeault.classOf C.dbar (C.curvature n))) ∧
      (∀ rel : C.RelativelyHolomorphic n,
        (∀ s : S, C.fiberKodairaSpencer s = 0) ∧
        C.curvature n = C.mixedRepresentative n rel ∧
        tensorAtiyahClass hf surj = k.toIntrinsicTensorH1 hk
          (k.exteriorDolbeaultTensorClass hk
            (GlobalDolbeault.classOf C.dbar (C.mixedRepresentative n rel)))) := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  dsimp only
  intro n
  let k := submersionAtlas hf surj
  let hk := submersionAtlas_inverseHolomorphic hf surj
  let C := k.exteriorCalculus hk
  have eq := tensorAtiyahClass_eq_dolbeault_curvature hf surj n
  refine ⟨(C.curvature n).property,eq,?_⟩
  intro rel
  have mixed := (C.mixedRepresentative_eq_curvature n rel).symm
  have hm := (k.chartImageAnalysis C rfl rfl).smoothMatrix
  refine ⟨fun s => C.fiberKodairaSpencer_eq_zero s hm n rel,mixed,?_⟩
  exact eq.trans (congrArg (fun r => k.toIntrinsicTensorH1 hk
    (k.exteriorDolbeaultTensorClass hk (GlobalDolbeault.classOf C.dbar r))) mixed)

end NonlinearHodge.PaperGeometry.Submersion