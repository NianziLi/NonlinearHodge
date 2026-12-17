import ComplexFiberBundle.Cohomology.Dolbeault.CanonicalImageTheorem
import ComplexFiberBundle.Geometry.HolomorphicConnections.PureConnectionExistence
import ComplexFiberBundle.Geometry.AtiyahClass.IntrinsicCurvatureClass
import ComplexFiberBundle.Cohomology.KodairaSpencer.FiberKodairaSpencer

/-! # The tangent extension and the curvature of a holomorphic submersion

The atlas is constructed by the inverse function theorem. Its degree-zero
Dolbeault operator is the intrinsic operator calculated in those charts.
The class of the curvature is realized by the sheaf of its local primitives. -/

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

local instance submersionImageHasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- The prescribed-connection form of Theorem 3.5. No topological
countability hypothesis is needed to compare the two classes. -/
theorem theorem_3_5_holomorphic_submersion
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    ∃ (U : CoverDolbeault.OpenCover X X)
      (k : AdaptedFrames.Atlas (E := E) (B := B) f U
        (ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ))
      (hinv : k.InverseHolomorphic), ∀ n : (k.imageCalculus hinv).PureConnection,
        (k.imageCalculus hinv).extensionClass =
          (k.imageCalculus hinv).curvatureClassViaImage (k.imageCalculusAnalysis hinv) n := by
  obtain ⟨U,k,hinv⟩ := Submersion.holomorphic_submersion_standard_atlas hf surj
  exact ⟨U,k,hinv,k.theorem_3_5_canonical_image hinv⟩

/-- Theorem 3.5 and its relatively holomorphic clause, including the
vanishing of the whole Kodaira–Spencer map in Theorem 1.1.
A pure connection exists on the usual Hausdorff σ-compact total space.
For every choice the curvature gives the tangent extension in sheaf H¹. -/
theorem holomorphic_submersion_curvature [T2Space X] [SigmaCompactSpace X]
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    ∃ (U : CoverDolbeault.OpenCover X X)
      (k : AdaptedFrames.Atlas (E := E) (B := B) f U
        (ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ)) (hinv : k.InverseHolomorphic),
      let C := k.imageCalculus hinv
      let h := k.imageCalculusAnalysis hinv
      Nonempty C.PureConnection ∧ ∀ n : C.PureConnection,
        C.extensionClass = C.curvatureClassViaImage h n ∧
        (∀ rel : C.RelativelyHolomorphic n,
          (∀ s : S, C.fiberKodairaSpencer s = 0) ∧
          C.curvature n = C.mixedRepresentative n rel ∧
          C.extensionClass = C.tensorClassOf h (C.mixedRepresentative n rel)
            (C.mixed_locallyExact n rel)) := by
  obtain ⟨U,k,hinv⟩ := Submersion.holomorphic_submersion_standard_atlas hf surj
  refine ⟨U,k,hinv,k.exists_pureConnection (k.imageCalculus hinv) rfl,?_⟩
  intro n
  exact ⟨k.theorem_3_5_canonical_image hinv n, fun rel =>
    ⟨fun s => (k.imageCalculus hinv).fiberKodairaSpencer_eq_zero s
      (k.imageCalculusAnalysis hinv).smoothMatrix n rel,
     ((k.imageCalculus hinv).mixedRepresentative_eq_curvature n rel).symm,
     (k.imageCalculus hinv).theorem_3_5_mixed_image _ n rel⟩⟩

end NonlinearHodge.PaperGeometry
