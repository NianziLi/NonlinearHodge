import NonlinearBKNMorphism.Geometry.HolomorphicConnections.RelativeCurvature
import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedPrecomposition
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultOperator
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.MixedBracket

/-! # Theorem 1.1 and Theorem 3.5 in adapted holomorphic coordinates -/

noncomputable section

open scoped Manifold NonlinearHodge.PaperGeometry.Theorem35
open TopologicalSpace CategoryTheory

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus

open CoverDolbeault SplittingCochains ComplexConnections

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

local notation "df" => TangentSequence.projection (E := E) (B := B) f
local notation "P" => verticalForms (E := E) (B := B) (f := f) C.smoothHom

/-- Analytic inputs for the positive-degree local resolution. Degree-zero
exactness follows from real differentiability and the chart rule. -/
structure LocalAnalysis : Prop where
  localSmooth : AnalyticResolution.Local (X := TopCat.of X) P
  localOne : AnalyticResolution.Local (X := TopCat.of X) C.oneForms
  smoothMatrix : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol
  localPrimitives : ∀ (O : Opens X) (r : Section C.oneForms O),
    C.dbar.d1 O r = 0 → ∀ x : O, ∃ (J : Opens X) (_ : x.val ∈ J)
      (j : J ≤ O) (a : Section P J), C.dbar.d0 J a = restrict C.oneForms j r
  precomp_smooth (O : Opens X) (a : Section C.smoothHom O)
      (q : k.holomorphicSequence.base.sections O) :
    (fun y : O => (a.val y).comp (q.val y)) ∈ C.smoothHom.regular O
  precomp_closed (O : Opens X) (r : Section C.oneForms O) (hr : C.dbar.d1 O r = 0)
      (q : k.holomorphicSequence.base.sections O) :
    (fun y : O => -((LinearMap.lcomp ℂ _ (q.val y)).comp (r.val y))) ∈
      AnalyticResolution.closedSections (X := TopCat.of X) C.dbar O

def LocalAnalysis.resolution (h : C.LocalAnalysis) : C.resolutionHypotheses where
  localSmooth := h.localSmooth
  localOne := h.localOne
  holomorphic_of_dbar :=
    k.holomorphic_of_dbar C.inverseHol C.dbar C.coordinateLaw h.smoothMatrix
  localPrimitives := h.localPrimitives
  precomposition :=
    ⟨⟨h.precomp_smooth, C.dbar_precomposition h.smoothMatrix⟩, h.precomp_closed⟩

/-- Actual pure splitting at each fiber of the complexified tangent sequence. -/
def complexifiedSplitting (nabla : C.PureConnection) (x : X) : PureSplitting (df x) :=
  ofLifts (df x) (nabla.oneZero.lift x) (nabla.conjugateZeroOne.lift x)

theorem holomorphicBlock_complexifiedSplitting (nabla : C.PureConnection) (x : X) :
    holomorphicBlock (df x) (C.complexifiedSplitting nabla x) = nabla.oneZero.lift x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rfl

theorem conjugateBlock_complexifiedSplitting (nabla : C.PureConnection) (x : X) :
    conjugateBlock (df x) (C.complexifiedSplitting nabla x) = nabla.conjugateZeroOne.lift x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rfl

/-- The (0,1) block of a pure splitting induces exactly the canonical lift
in the quotient, irrespective of its conjugate vertical part. -/
theorem quotient_complexifiedSplitting (nabla : C.PureConnection) (x : X)
    (v : Conj (TangentSpace 𝓘(ℂ,B) (f x))) :
    quotientProjection (df x) ((C.complexifiedSplitting nabla x).val (0, v)) =
      (canonicalDolbeault (df x)).val v := by
  apply Prod.ext
  · exact map_zero (nabla.oneZero.lift x).val
  · exact (nabla.conjugateZeroOne.lift x).property v

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- The class of the global curvature equals the extension class. -/
theorem extension_eq_curvature (h : C.LocalAnalysis) (nabla : C.PureConnection) :
    C.extensionClass = C.curvatureSheafClass (h.resolution C) nabla :=
  theorem_3_5_of_adapted_charts C (h.resolution C) nabla

/-- The relatively holomorphic conclusion in Theorem 3.5. -/
theorem extension_eq_mixed_of_localAnalysis (h : C.LocalAnalysis) (nabla : C.PureConnection)
    (relative : C.RelativelyHolomorphic nabla) :
    C.extensionClass = k.holomorphicSequence.toTensorH1
      (Theorem35.analyticSheafClass C.presentation k.holomorphicSequence
        k.regularPrecomposition (h.resolution C)
        (GlobalDolbeault.classOf C.dbar (C.mixedRepresentative nabla relative))) :=
  C.extension_eq_mixedCurvature (h.resolution C) nabla relative

section Bracket

open Filter
open scoped Topology

/-- The vector-valued vertical coefficient of the horizontal lift in a
fixed base direction. The extended matrix is only used on the chart germ. -/
def gammaVector (nabla : C.PureConnection) (i : ι) (b : B) (y : B × V) : V :=
  ((HolomorphicKernel.coordinateMatrix (k.tests C.inverseHol)
    (HolomorphicFrames.homFrames k.baseFrame k.totalFrame) (U.U i)
    (C.correctionCochain nabla i) i y) b).2

theorem differentiableAt_gammaVector (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol)
    (nabla : C.PureConnection) (i : ι) (x : U.U i) (b : B) :
    DifferentiableAt ℝ (C.gammaVector nabla i b) (k.chart i x.val) := by
  let L : (B →L[ℂ] B × V) →L[ℂ] V :=
    (ContinuousLinearMap.snd ℂ B V).comp (ContinuousLinearMap.apply ℂ (B × V) b)
  have hl : DifferentiableAt ℝ L
      (HolomorphicKernel.coordinateMatrix (k.tests C.inverseHol)
        (HolomorphicFrames.homFrames k.baseFrame k.totalFrame) (U.U i)
        (C.correctionCochain nabla i) i (k.chart i x.val)) :=
    L.differentiableAt.restrictScalars ℝ
  exact hl.comp _ (smooth (U.U i) (C.correctionCochain nabla i) i x x.property)

theorem gammaVector_component (nabla : C.PureConnection) (i : ι) (x : U.U i)
    (b : B) (φ : Module.Dual ℂ V) :
    (fun p => φ (C.gammaVector nabla i b p)) =ᶠ[𝓝 (k.chart i x.val)]
      C.gamma nabla i (b, φ) := by
  have he := k.coefficient_germ C.inverseHol i (C.correctionCochain nabla i) x (b, φ)
  rw [← HolomorphicKernel.component_coordinateMatrix] at he
  exact he

/-- Relative holomorphicity tested by scalar coefficients gives complex
differentiability of the entire vertical coefficient along the fiber. -/
theorem differentiableAt_fiber_gammaVector (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol)
    (nabla : C.PureConnection) (relative : C.RelativelyHolomorphic nabla)
    (i : ι) (x : U.U i) (b : B) :
    let p := k.chart i x.val
    DifferentiableAt ℂ (fun z => C.gammaVector nabla i b (p.1, z)) p.2 := by
  let p := k.chart i x.val
  let F := C.gammaVector nabla i b ∘ fun z => (p.1, z)
  have hslice := hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2
  have hreal : DifferentiableAt ℝ F p.2 :=
    (C.differentiableAt_gammaVector smooth nabla i x b).comp p.2
      (hslice.differentiableAt.restrictScalars ℝ)
  change DifferentiableAt ℂ F p.2
  apply LocalDolbeault.differentiableAt_of_dbar_eq_zero hreal
  ext v
  change LocalDolbeault.dbar F p.2 v = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let L := LinearMap.toContinuousLinearMap φ
  have hcalc := LocalDolbeault.dbar_holomorphic_comp L.differentiableAt hreal v
  rw [L.fderiv] at hcalc
  have hcomp := (C.gammaVector_component nabla i x b φ).comp_tendsto hslice.continuousAt.tendsto
  change L ∘ F =ᶠ[𝓝 p.2] C.gamma nabla i (b, φ) ∘ (fun z => (p.1, z)) at hcomp
  rw [LocalDolbeault.dbar_congr_germ hcomp] at hcalc
  have hzero := LocalDolbeault.dbar_eq_zero_of_differentiableAt (relative i x (b, φ))
  change LocalDolbeault.dbar (C.gamma nabla i (b, φ) ∘ fun z => (p.1, z)) p.2 = 0 at hzero
  rw [hzero, ContinuousLinearMap.zero_apply] at hcalc
  exact hcalc.symm

/-- The global mixed curvature reads in each adapted chart as the actual
local Lie bracket of the canonical antiholomorphic lift and the (1,0) lift. -/
theorem mixedCurvature_bracket (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol) (nabla : C.PureConnection)
    (relative : C.RelativelyHolomorphic nabla) (i : ι) (x : U.U i)
    (b w : B) (φ : Module.Dual ℂ V) :
    k.coefficientEval i x (b, φ) (C.mixedCurvature nabla x.val ((k.baseD i x).symm w)) =
      φ (MixedBracket.projected (C.gammaVector nabla i b) b (k.chart i x.val) (w, 0)) := by
  rw [C.mixedCurvature_coordinate nabla relative]
  let p := k.chart i x.val
  have germ := (C.gammaVector_component nabla i x b φ).comp_tendsto
    ((hasFDerivAt_prodMk_left (𝕜 := ℂ) p.1 p.2).continuousAt.tendsto)
  change LocalDolbeault.dbar (C.gamma nabla i (b, φ) ∘ fun e => (e, p.2)) p.1 w =
    φ (MixedBracket.projected (C.gammaVector nabla i b) b p (w, 0))
  rw [← LocalDolbeault.dbar_congr_germ germ]
  exact (MixedBracket.projected_horizontal_component (C.differentiableAt_gammaVector smooth nabla i x b)
    b w (LinearMap.toContinuousLinearMap φ)).symm

end Bracket

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
