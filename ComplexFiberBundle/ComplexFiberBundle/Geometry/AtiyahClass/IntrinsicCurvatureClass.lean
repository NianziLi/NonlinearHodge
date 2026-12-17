import ComplexFiberBundle.Geometry.AtiyahClass.CurvatureObstruction
import ComplexFiberBundle.Geometry.ComplexBundles.SmoothFormModel
import ComplexFiberBundle.Cohomology.Sheaves.FiberTangentSheaf

/-! # The curvature obstruction and Kodaira–Spencer map in intrinsic coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

open scoped Manifold
open TopologicalSpace CategoryTheory

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

local notation "P" => verticalForms (E := E) (B := B) (f := f) C.smoothHom
local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

local instance : ∀ x : X, FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B) (f x)) :=
  fun _ => (inferInstance : FiniteDimensional ℂ B)

local notation "Cp" => C.presentation
local notation "rule" => k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients

/-- The class of any closed, locally exact form in the tensor coefficient
sheaf, defined independently of a horizontal connection. -/
def tensorClassOf (h : C.ImageAnalysis) (r : GlobalDolbeault.Closed C.dbar)
    (hloc : AnalyticResolution.LocallyExact (X := TopCat.of X) C.dbar ⊤ r.val.val) :=
  let I := h.inputs C
  let sectionR : I.imageResolution.closed.sections ⊤ := ⟨r.val.val, hloc⟩
  k.holomorphicSequence.toTensorH1
    (I.imageClass (I.imageShortExact
        (k.holomorphic_of_dbar C.inverseHol C.dbar C.coordinateLaw h.smoothMatrix))
      ⟨GlobalDolbeault.classOf C.dbar r, sectionR, rfl⟩)

/-- Relative holomorphicity identifies a locally exact representative of
the mixed bracket curvature. -/
theorem mixed_locallyExact (n : C.PureConnection) (rel : C.RelativelyHolomorphic n) :
    AnalyticResolution.LocallyExact (X := TopCat.of X) C.dbar ⊤
      (C.mixedRepresentative n rel).val.val := by
  rw [C.mixedRepresentative_eq_curvature n rel]
  exact Theorem35.curvature_locallyExact Cp n.oneZero (C.slope n) rule

theorem theorem_3_5_mixed_image (h : C.ImageAnalysis) (n : C.PureConnection)
    (rel : C.RelativelyHolomorphic n) :
    C.extensionClass = C.tensorClassOf h (C.mixedRepresentative n rel) (C.mixed_locallyExact n rel) := by
  have realize (r : GlobalDolbeault.Closed C.dbar) (e : r = C.curvature n)
      (hr : AnalyticResolution.LocallyExact (X := TopCat.of X) C.dbar ⊤ r.val.val) :
      C.extensionClass = C.tensorClassOf h r hr := by
    subst r
    exact C.theorem_3_5_image h n
  exact realize _ (C.mixedRepresentative_eq_curvature n rel) _

/-- Theorem 1.1 with the intrinsic tangent sheaf on each actual fiber,
and the relative clause of Theorem 3.5 in the same sheaf H¹. -/
theorem theorem_1_1_intrinsic
    (hM : C.smoothHom = k.smoothHomForms) (hQ : C.oneForms = k.smoothOneForms)
    (n : C.PureConnection) :
    let h := k.chartImageAnalysis C hM hQ
    C.extensionClass = C.curvatureClassViaImage h n ∧
      (∀ rel : C.RelativelyHolomorphic n,
        (∀ (s : S) (x : Atlas.Fiber f s) (v : TangentSpace 𝓘(ℂ,B) s),
          C.intrinsicKodairaSpencerAt s x v = 0) ∧
        C.curvature n = C.mixedRepresentative n rel ∧
        C.extensionClass = C.tensorClassOf h (C.mixedRepresentative n rel) (C.mixed_locallyExact n rel)) := by
  let h := k.chartImageAnalysis C hM hQ
  exact ⟨C.theorem_3_5_image h n, fun rel =>
    ⟨fun s x v => C.intrinsicKodairaSpencerAt_eq_zero s x h.smoothMatrix n rel v,
      (C.mixedRepresentative_eq_curvature n rel).symm, C.theorem_3_5_mixed_image h n rel⟩⟩

/-- In the actual global Dolbeault quotient the zero class detects a
holomorphic splitting even before passage to sheaf cohomology. -/
theorem dolbeault_zero_iff_global_splitting
    (reg : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol)
    (n : C.PureConnection) :
    GlobalDolbeault.classOf C.dbar (C.curvature n) = GlobalDolbeault.classOf C.dbar 0 ↔
      k.holomorphicSequence.HasGlobalSplitting := by
  rw [eq_comm, GlobalDolbeault.class_eq_iff]
  simpa only [Submodule.coe_zero, sub_zero] using C.global_curvature_exact_iff_splitting reg n

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
