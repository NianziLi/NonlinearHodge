import NonlinearBKNMorphism.Geometry.AtiyahClass.CurvatureClassComparison
import NonlinearBKNMorphism.Geometry.AtiyahClass.LocalCurvatureIdentities
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultImage

/-! # Theorem 3.5 via the actual Dolbeault image sheaf -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

namespace NonlinearHodge.PaperGeometry.Theorem35

open CategoryTheory TopologicalSpace CoverDolbeault SplittingCochains
open DolbeaultExtension AnalyticResolution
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
  (inputs : Inputs P.dbar seq)
  (nabla : P.Connection)
  (slope : (i : ι) → U.U i → B → V)
  (chartRule : P.frames.Compatible P.dbar)

/-- The coordinate computation supplies a local primitive of the global
curvature at every point. -/
theorem curvature_locallyExact :
    LocallyExact (X := TopCat.of X) P.dbar (⊤ : Opens X) (P.curvatureForm nabla slope chartRule).val.val := by
  intro x
  obtain ⟨i, hi⟩ := U.covers x.val
  refine ⟨U.U i, hi, le_top, correction P.holSmooth P.sigma nabla i, ?_⟩
  funext y
  exact P.frames.local_eq_of_represents chartRule
    (P.curvatureForm_spec nabla slope chartRule) i y

def curvatureImageSection : inputs.imageResolution.closed.sections ⊤ :=
  ⟨(P.curvatureForm nabla slope chartRule).val.val, curvature_locallyExact P nabla slope chartRule⟩

include comp in
/-- Local lifts through the original tangent sequence transport to local
primitives of the signed curvature under the smooth correction. -/
theorem imageLocalRules (rules : PrecompositionFirst P seq) :
    LocalRules inputs.imageResolution (fun x => (nabla.lift x).val)
      (fun x => (nabla.lift x).property)
      (fun x => (P.curvatureForm nabla slope chartRule).val.val ⟨x, trivial⟩) where
  middleRegular := fun a ha => (middleSection P seq comp rules nabla ⟨a, ha⟩).property
  rightRegular := by
    intro O a ha x
    obtain ⟨J, j, ⟨t, ht⟩, hx⟩ := seq.local_lift_of_splittings U.U U.covers
      (fun i => ⟨fun y => (P.sigma.lift i y).val, (comp.ambient _).1 (P.sigma.regular i)⟩)
      (fun i y => LinearMap.ext fun v => (P.sigma.lift i y).property v)
      comp.precomp O ⟨a, ha⟩ x.val x.property
    refine ⟨J, hx, leOfHom j, middleSection P seq comp rules nabla t, ?_⟩
    funext y
    have h := middleSection_dbar P seq comp rules nabla slope chartRule J t y
    rw [ht] at h
    exact h
  localDerivative a x := middleSection_dbar P seq comp rules nabla slope chartRule _ a x

theorem asClosed_curvatureImageSection :
    inputs.asClosed (curvatureImageSection P seq inputs nabla slope chartRule) =
      P.curvatureForm nabla slope chartRule := by
  apply Subtype.ext
  apply Subtype.ext
  exact inputs.asClosed_val _

theorem curvatureClass_mem_image :
    P.curvatureClass nabla slope chartRule ∈
      Set.range (fun r => GlobalDolbeault.classOf P.dbar (inputs.asClosed r)) :=
  ⟨curvatureImageSection P seq inputs nabla slope chartRule,
    congrArg (GlobalDolbeault.classOf P.dbar)
      (asClosed_curvatureImageSection P seq inputs nabla slope chartRule)⟩

variable (kernelHol : ∀ (O : Opens X)
  (s : Section (verticalForms (E := E) (B := B) (f := f) P.smoothHom) O),
  P.dbar.d0 O s = 0 → seq.coefficient.pred s.val)

/-- The boundary of minus the global curvature section in the short exact
image sequence is the extension class of the holomorphic tangent sequence.
No local solvability for general closed forms is needed. -/
theorem theorem_3_5_image (rules : PrecompositionFirst P seq) :
    A P seq comp = SheafComparison.boundaryOfSection
      (inputs.imageShortExact kernelHol) (-(curvatureImageSection P seq inputs nabla slope chartRule)) :=
  eq_of_extension_diagram inputs.imageResolution (TangentConnecting.shortExact seq P.sigma comp)
    (inputs.imageShortExact kernelHol) (fun x => (nabla.lift x).val) (fun x => (nabla.lift x).property)
    (curvatureImageSection P seq inputs nabla slope chartRule)
    (imageLocalRules P seq comp inputs nabla slope chartRule rules)

/-- The actual class computed in the global Dolbeault quotient, realized
in sheaf cohomology through the image sequence. -/
def curvatureClassInSheaf : Sheaf.H.{u+1} seq.coefficient.sheaf 1 :=
  inputs.imageClass (inputs.imageShortExact kernelHol)
    ⟨P.curvatureClass nabla slope chartRule, curvatureClass_mem_image P seq inputs nabla slope chartRule⟩

theorem curvatureClassInSheaf_eq_boundary :
    curvatureClassInSheaf P seq inputs nabla slope chartRule kernelHol =
      SheafComparison.boundaryOfSection (inputs.imageShortExact kernelHol)
        (-(curvatureImageSection P seq inputs nabla slope chartRule)) := by
  unfold curvatureClassInSheaf
  rw [show (⟨P.curvatureClass nabla slope chartRule, curvatureClass_mem_image P seq inputs nabla slope chartRule⟩ :
      Set.range (fun r => GlobalDolbeault.classOf P.dbar (inputs.asClosed r))) =
      ⟨GlobalDolbeault.classOf P.dbar (inputs.asClosed
        (curvatureImageSection P seq inputs nabla slope chartRule)),
          curvatureImageSection P seq inputs nabla slope chartRule, rfl⟩ from
    Subtype.ext (congrArg (GlobalDolbeault.classOf P.dbar)
      (asClosed_curvatureImageSection P seq inputs nabla slope chartRule).symm)]
  exact inputs.imageClass_classOf (inputs.imageShortExact kernelHol) _

local instance instFiniteDimensionalComplexTangentSpaceModelWithCornersSelf_paperGeometry [FiniteDimensional ℂ B] :
    ∀ x : X, FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B) (f x)) :=
  fun _ => (inferInstance : FiniteDimensional ℂ B)

/-- The same identity with the coefficient sheaf of the paper,
(f^*\Omega^1_S \otimes T_{X/S}). -/
theorem theorem_3_5_image_tensor [FiniteDimensional ℂ B] (rules : PrecompositionFirst P seq) :
    seq.toTensorH1 (A P seq comp) =
      seq.toTensorH1 (curvatureClassInSheaf P seq inputs nabla slope chartRule kernelHol) := by
  rw [curvatureClassInSheaf_eq_boundary]
  exact congrArg seq.toTensorH1 (theorem_3_5_image P seq comp inputs nabla slope chartRule kernelHol rules)

end NonlinearHodge.PaperGeometry.Theorem35
