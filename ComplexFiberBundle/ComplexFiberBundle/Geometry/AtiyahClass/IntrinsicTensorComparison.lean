import ComplexFiberBundle.Cohomology.TensorProducts.IntrinsicTensorSheaf
import ComplexFiberBundle.Geometry.HolomorphicConnections.HolomorphicFibrationTheorem

/-! # Theorem 3.5 in the sheaf tensor product over the holomorphic functions

The coefficient object is the sheafification of the presheaf of sectionwise
tensor products over the rings of holomorphic functions. The extension class
comes from the identity endomorphism of the pulled-back tangent bundle under
the connecting map. The curvature class comes from the global form and its
local Dolbeault primitives. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : CoverDolbeault.OpenCover X ι}

local instance intrinsicTensorSheafExtInstance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

namespace AdaptedFrames.Atlas

variable (k : Atlas (E := E) (B := B) f U V) (hinv : k.InverseHolomorphic)

local instance intrinsicTensorBaseTangentFinite : ∀ x : X, FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B) (f x)) :=
  fun _ => (inferInstance : FiniteDimensional ℂ B)

/-- H¹ of the ordinary sheaf tensor product f*Ω_S ⊗_{𝒪_X} T_{X/S}. -/
abbrev intrinsicTensorH1 :=
  Sheaf.H.{u+1} ((SheafOfModules.toSheaf (HolomorphicFrames.scalarRingSheaf E (TopCat.of X))).obj
    k.cotangentTensorSheaf) 1

/-- Transport the Hom coefficient by the native O_X-linear contraction isomorphism. -/
def homToIntrinsicTensorH1 :
    Sheaf.H.{u+1} k.holomorphicSequence.coefficient.sheaf 1 ≃+ k.intrinsicTensorH1 :=
  ((Abelian.extFunctorObj (SheafComparison.IntegerSheaf.{u,u} (TopCat.of X)) 1).mapIso
    (k.cotangentTensorAdditiveIso hinv).symm).addCommGroupIsoToAddEquiv

/-- The comparison from holomorphic sections of the fiberwise tensor model
to the sheafification of the tensor of section modules. -/
def toIntrinsicTensorH1 :
    Sheaf.H.{u+1} k.holomorphicSequence.tensorCoefficient.sheaf 1 ≃+ k.intrinsicTensorH1 :=
  k.holomorphicSequence.toTensorH1.symm.trans (k.homToIntrinsicTensorH1 hinv)

/-- The connecting image of the identity in the cohomology of the sheaf tensor. -/
def intrinsicExtensionClass : k.intrinsicTensorH1 :=
  k.homToIntrinsicTensorH1 hinv
    (Theorem35.A (k.imageCalculus hinv).presentation k.holomorphicSequence k.regularPrecomposition)

/-- The class of the curvature, obtained from the closed form by its local primitives. -/
def intrinsicCurvatureClass (nabla : (k.imageCalculus hinv).PureConnection) : k.intrinsicTensorH1 :=
  k.toIntrinsicTensorH1 hinv
    ((k.imageCalculus hinv).curvatureClassViaImage (k.imageCalculusAnalysis hinv) nabla)

theorem intrinsicTensorH1_extension :
    k.toIntrinsicTensorH1 hinv (k.imageCalculus hinv).extensionClass = k.intrinsicExtensionClass hinv :=
  congrArg (k.homToIntrinsicTensorH1 hinv)
    (k.holomorphicSequence.toTensorH1.symm_apply_apply _)

/-- Theorem 3.5 with coefficients in the sheaf tensor product over 𝒪_X. -/
theorem theorem_3_5_sheaf_tensor (nabla : (k.imageCalculus hinv).PureConnection) :
    k.intrinsicExtensionClass hinv = k.intrinsicCurvatureClass hinv nabla :=
  (k.intrinsicTensorH1_extension hinv).symm.trans
    (congrArg (k.toIntrinsicTensorH1 hinv) (k.theorem_3_5_canonical_image hinv nabla))

end AdaptedFrames.Atlas

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 X] [IsManifold 𝓘(ℂ,B) 1 S]

/-- A holomorphic submersion admits adapted charts on which every pure connection
represents its extension class in the cohomology of the intrinsic sheaf tensor. -/
theorem theorem_3_5_holomorphic_submersion_tensor
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    ∃ (U : CoverDolbeault.OpenCover X X)
      (k : AdaptedFrames.Atlas (E := E) (B := B) f U
        (ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ))
      (hinv : k.InverseHolomorphic), ∀ n : (k.imageCalculus hinv).PureConnection,
        k.intrinsicExtensionClass hinv = k.intrinsicCurvatureClass hinv n := by
  obtain ⟨U,k,hinv⟩ := Submersion.holomorphic_submersion_standard_atlas hf surj
  exact ⟨U,k,hinv,k.theorem_3_5_sheaf_tensor hinv⟩

/-- The relatively holomorphic clause in the same intrinsic cohomology group,
together with existence of a pure connection on a Hausdorff σ-compact total space. -/
theorem holomorphic_submersion_tensor_curvature [T2Space X] [SigmaCompactSpace X]
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x)) :
    ∃ (U : CoverDolbeault.OpenCover X X)
      (k : AdaptedFrames.Atlas (E := E) (B := B) f U
        (ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ))
      (hinv : k.InverseHolomorphic),
      let C := k.imageCalculus hinv
      let h := k.imageCalculusAnalysis hinv
      Nonempty C.PureConnection ∧ ∀ n : C.PureConnection,
        k.intrinsicExtensionClass hinv = k.intrinsicCurvatureClass hinv n ∧
        ∀ rel : C.RelativelyHolomorphic n,
          (∀ s : S, C.fiberKodairaSpencer s = 0) ∧ C.curvature n = C.mixedRepresentative n rel ∧
          k.intrinsicExtensionClass hinv = k.toIntrinsicTensorH1 hinv
            (C.tensorClassOf h (C.mixedRepresentative n rel) (C.mixed_locallyExact n rel)) := by
  obtain ⟨U,k,hinv,existsConnection,h⟩ := holomorphic_submersion_curvature hf surj
  refine ⟨U,k,hinv,existsConnection,fun n => ⟨k.theorem_3_5_sheaf_tensor hinv n, fun rel => ?_⟩⟩
  obtain ⟨hKS,hform,hclass⟩ := (h n).2 rel
  exact ⟨hKS,hform,(k.intrinsicTensorH1_extension hinv).symm.trans
    (congrArg (k.toIntrinsicTensorH1 hinv) hclass)⟩

end NonlinearHodge.PaperGeometry
