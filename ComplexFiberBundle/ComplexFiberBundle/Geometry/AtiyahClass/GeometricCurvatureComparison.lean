import ComplexFiberBundle.Geometry.ComplexBundles.ExteriorCalculus
import ComplexFiberBundle.Geometry.HolomorphicConnections.PureConnectionExistence
import ComplexFiberBundle.Geometry.AtiyahClass.IntrinsicCurvatureClass
import ComplexFiberBundle.Cohomology.KodairaSpencer.FiberKodairaSpencer

/-! # Theorem 3.5 with the exterior Dolbeault differential on all smooth one-forms -/

noncomputable section

open scoped Manifold
open CategoryTheory

namespace NonlinearHodge.PaperGeometry

universe u
variable {X S E B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  {f : X → S}

local instance submersionExteriorHasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- Theorems 1.3 and 3.5 for a holomorphic submersion. Closedness is
with respect to the exterior Dolbeault derivative on all smooth one-forms.
The class on the right is the sheaf realization of this particular closed
form, using its explicit chartwise primitives. -/
theorem theorem_3_5_geometric
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    ∃ (U : CoverDolbeault.OpenCover X X)
      (k : AdaptedFrames.Atlas (E := E) (B := B) f U
        (ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ))
      (hinv : k.InverseHolomorphic),
      let C := k.exteriorCalculus hinv
      let h := k.chartImageAnalysis C rfl rfl
      ∀ n : C.PureConnection,
        k.exteriorDbar hinv ⊤ (C.curvature n).val = 0 ∧
        C.extensionClass = C.curvatureClassViaImage h n ∧
        (∀ rel : C.RelativelyHolomorphic n,
          (∀ s : S, C.fiberKodairaSpencer s = 0) ∧
          C.curvature n = C.mixedRepresentative n rel ∧
          C.extensionClass = C.tensorClassOf h (C.mixedRepresentative n rel)
            (C.mixed_locallyExact n rel)) := by
  obtain ⟨U,k,hinv⟩ := Submersion.holomorphic_submersion_standard_atlas hf surj
  refine ⟨U,k,hinv,?_⟩
  intro C h n
  exact ⟨(C.curvature n).property, C.theorem_3_5_image h n, fun rel =>
    ⟨fun s => C.fiberKodairaSpencer_eq_zero s h.smoothMatrix n rel,
      (C.mixedRepresentative_eq_curvature n rel).symm,
      C.theorem_3_5_mixed_image h n rel⟩⟩

/-- The geometric form of Theorem 3.5 with a smooth type-preserving
right inverse to the complexified differential, as in the paper. -/
theorem theorem_3_5_geometric_complexified
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    ∃ (U : CoverDolbeault.OpenCover X X)
      (k : AdaptedFrames.Atlas (E := E) (B := B) f U
        (ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ))
      (hinv : k.InverseHolomorphic),
      let C := k.exteriorCalculus hinv
      let h := k.chartImageAnalysis C rfl rfl
      ∀ σ : C.SmoothComplexSplitting,
        let n := C.pureConnectionEquiv σ
        k.exteriorDbar hinv ⊤ (C.curvature n).val = 0 ∧
        C.extensionClass = C.curvatureClassViaImage h n ∧
        (∀ rel : C.RelativelyHolomorphic n,
          (∀ s : S, C.fiberKodairaSpencer s = 0) ∧
          C.curvature n = C.mixedRepresentative n rel ∧
          C.extensionClass = C.tensorClassOf h (C.mixedRepresentative n rel)
            (C.mixed_locallyExact n rel)) := by
  obtain ⟨U,k,hinv, h⟩ := theorem_3_5_geometric hf surj
  exact ⟨U,k,hinv, fun σ => h ((k.exteriorCalculus hinv).pureConnectionEquiv σ)⟩

end NonlinearHodge.PaperGeometry
