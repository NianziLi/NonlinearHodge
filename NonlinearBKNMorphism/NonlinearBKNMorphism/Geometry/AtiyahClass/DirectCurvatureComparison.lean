import NonlinearBKNMorphism.Geometry.AtiyahClass.CurvatureClassComparison
import NonlinearBKNMorphism.Cohomology.Dolbeault.SignedDolbeaultClass
import NonlinearBKNMorphism.Cohomology.Dolbeault.AnalyticResolution
import NonlinearBKNMorphism.Geometry.AtiyahClass.LocalCurvatureIdentities

/-!
# Theorem 3.5 directly from the short Dolbeault resolution

The argument uses the same f, tangent sequence, pure connection and globally
closed curvature tensor as the Čech proof. The map out of global Dolbeault
cohomology is constructed using the differential of the short resolution.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace NonlinearHodge.PaperGeometry.Theorem35

open CategoryTheory CoverDolbeault
open scoped Manifold

universe u

variable {X S E B V ι I : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι}

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

variable (P : Presentation (E := E) (B := B) f U V I)
  (seq : TangentConnecting.Sequence (E := E) (B := B) f)
  (comp : TangentConnecting.RegularPrecomposition P.holHom seq)
  (res : DolbeaultExtension.Resolution seq (fun x => TangentSpace 𝓘(ℂ,E) x))
  (exactResolution : res.shortComplex.ShortExact)
  (maps : SignedDolbeaultClass.SectionMaps P.dbar res.shortComplex)

/-- A second sheaf-cohomology proof using the signed connecting map of the
short Dolbeault resolution on the actual global Dolbeault class. Inputs
include exactness of that analytic resolution, agreement of its global
sections with the chosen form calculus, and the local product rule for the
vertical correction. No comparison between cohomology groups is required. -/
theorem theorem_3_5_direct (nabla : P.Connection)
    (slope : (i : ι) → U.U i → B → V) (chartRule : P.frames.Compatible P.dbar)
    (pointwise : ∀ r : GlobalDolbeault.Closed P.dbar, ∀ x,
      (maps.closed r).val x = r.val.val x)
    (rules : DolbeaultExtension.LocalRules res (fun x => (nabla.lift x).val)
      (fun x => (nabla.lift x).property)
      (fun x => (P.curvatureForm nabla slope chartRule).val.val ⟨x, trivial⟩)) :
    A P seq comp = SignedDolbeaultClass.realization.{u,u+1} (X := X) P.dbar exactResolution maps
      (P.curvatureClass nabla slope chartRule) := by
  let r := P.curvatureForm nabla slope chartRule
  have eqFun : (fun x => (maps.closed r).val ⟨x, trivial⟩) =
      fun x => r.val.val ⟨x, trivial⟩ := funext (fun x => pointwise r ⟨x, trivial⟩)
  have hrules : DolbeaultExtension.LocalRules res (fun x => (nabla.lift x).val)
      (fun x => (nabla.lift x).property) (fun x => (maps.closed r).val ⟨x, trivial⟩) := by
    rw [eqFun]
    exact rules
  exact DolbeaultExtension.eq_of_extension_diagram.{u,u+1} (X := TopCat.of X) res (TangentConnecting.shortExact seq P.sigma comp)
    exactResolution (fun x => (nabla.lift x).val) (fun x => (nabla.lift x).property)
    (maps.closed r) hrules

/-- Construct the analytic resolution from the differential already used by
the coordinate proof. The inclusions of holomorphic sections and the fact
that their Dolbeault derivative vanishes follow from the presentation. -/
def resolutionInputs
    (localSmooth : AnalyticResolution.Local (X := TopCat.of X) (SplittingCochains.verticalForms
      (E := E) (B := B) (f := f) P.smoothHom))
    (localOne : AnalyticResolution.Local (X := TopCat.of X) P.oneForms) :
    AnalyticResolution.Inputs (X := TopCat.of X) P.dbar seq where
  localSmooth := localSmooth
  localOne := localOne
  holSmooth := fun {O} _a ha => P.holSmooth O ((comp.ambient _).2 ha)
  dbarHol := fun {O} a ha => P.holKernel O a ((comp.ambient _).2 ha)

/-- Analytic facts about the sheaves on arbitrary opens. These are uniform in
the pure connection, the curvature, the coverwise splitting, and the class
to be compared. The primitive condition is the local Dolbeault–Poincaré lemma. -/
structure AnalyticHypotheses : Prop where
  localSmooth : AnalyticResolution.Local (X := TopCat.of X) (SplittingCochains.verticalForms
    (E := E) (B := B) (f := f) P.smoothHom)
  localOne : AnalyticResolution.Local (X := TopCat.of X) P.oneForms
  holomorphic_of_dbar : ∀ (O : TopologicalSpace.Opens X)
    (a : Section (SplittingCochains.verticalForms (E := E) (B := B) (f := f) P.smoothHom) O),
    P.dbar.d0 O a = 0 → seq.coefficient.pred a.val
  localPrimitives : ∀ (O : TopologicalSpace.Opens X) (r : Section P.oneForms O),
    P.dbar.d1 O r = 0 → ∀ x : O, ∃ (J : TopologicalSpace.Opens X) (_ : x.val ∈ J)
      (j : J ≤ O) (a : Section (SplittingCochains.verticalForms (E := E) (B := B) (f := f) P.smoothHom) J),
      P.dbar.d0 J a = restrict P.oneForms j r
  precomposition : PrecompositionCalculus P seq

variable (analysis : AnalyticHypotheses P seq)

def analyticSheafClass (c : GlobalDolbeault.H1 P.dbar) : Sheaf.H.{u+1} seq.coefficient.sheaf 1 :=
  let inputs := resolutionInputs P seq comp analysis.localSmooth analysis.localOne
  SignedDolbeaultClass.realization.{u,u+1} (X := X) P.dbar
    (inputs.shortExact analysis.holomorphic_of_dbar analysis.localPrimitives) inputs.sectionMaps c

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The map used by the theorem embeds global Dolbeault cohomology in sheaf cohomology.
Fine-sheaf acyclicity is only needed for the additional surjectivity assertion. -/
theorem analyticSheafClass_injective :
    Function.Injective (analyticSheafClass P seq comp analysis) := by
  let inputs := resolutionInputs P seq comp analysis.localSmooth analysis.localOne
  exact inputs.realization_injective (inputs.shortExact analysis.holomorphic_of_dbar analysis.localPrimitives)

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem analyticSheafClass_bijective
    (acyclic : Subsingleton (Sheaf.H.{u+1}
      (resolutionInputs P seq comp analysis.localSmooth analysis.localOne).resolution.smooth.sheaf 1)) :
    Function.Bijective (analyticSheafClass P seq comp analysis) := by
  let inputs := resolutionInputs P seq comp analysis.localSmooth analysis.localOne
  exact inputs.realization_bijective (inputs.shortExact analysis.holomorphic_of_dbar analysis.localPrimitives) acyclic

/-- The sheaf extension class equals the class of the independently constructed
global curvature tensor, via the short Dolbeault resolution of the very same
coefficient sheaf. The sheaf resolution, exactness and naturality of the Ext
class, and the formula for the curvature are used in the proof. -/
theorem theorem_3_5_analytic (nabla : P.Connection) (slope : (i : ι) → U.U i → B → V)
    (chartRule : P.frames.Compatible P.dbar) :
    A P seq comp = analyticSheafClass P seq comp analysis (P.curvatureClass nabla slope chartRule) := by
  let inputs := resolutionInputs P seq comp analysis.localSmooth analysis.localOne
  exact theorem_3_5_direct P seq comp inputs.resolution
    (inputs.shortExact analysis.holomorphic_of_dbar analysis.localPrimitives) inputs.sectionMaps
    nabla slope chartRule inputs.closed_apply
    (localRules_of_precomposition P seq comp nabla slope chartRule inputs analysis.precomposition)

local instance instFiniteDimensionalComplexTangentSpaceModelWithCornersSelf_paperGeometry [FiniteDimensional ℂ B] : ∀ x : X, FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B) (f x)) :=
  fun _ => (inferInstance : FiniteDimensional ℂ B)

/-- Tensor-coefficient form in H¹(X, f*Ω ⊗ T_(X/S)), obtained by the
fiberwise contraction equivalence for finite-dimensional base tangents. -/
theorem theorem_3_5_analytic_tensor [FiniteDimensional ℂ B] (nabla : P.Connection)
    (slope : (i : ι) → U.U i → B → V) (chartRule : P.frames.Compatible P.dbar) :
    seq.toTensorH1 (A P seq comp) = seq.toTensorH1 (analyticSheafClass P seq comp analysis
      (P.curvatureClass nabla slope chartRule)) :=
  congrArg seq.toTensorH1 (theorem_3_5_analytic P seq comp analysis nabla slope chartRule)

end NonlinearHodge.PaperGeometry.Theorem35
