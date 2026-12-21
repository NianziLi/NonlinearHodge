import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedDolbeaultLaw
import NonlinearBKNMorphism.Geometry.AtiyahClass.DirectCurvatureComparison
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.ComplexConnections

/-! # Li–Sheng, Theorem 3.5, for the actual Jacobians of an adapted atlas

The left-hand side is the connecting image of the identity section of f*TS
in the Hom sequence of df, carried to tensor coefficients. The right-hand
side is the sheaf cohomology class of the global (0,1)-form characterized
in these same coordinates by the formula −(R_KS + R_A1). The theorem
constructs its presentation from the analytic data below.
-/

noncomputable section

open scoped Manifold NonlinearHodge.PaperGeometry.Theorem35
open CategoryTheory TopologicalSpace

namespace NonlinearHodge.PaperGeometry.AdaptedFrames

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- Regularity and Dolbeault data independent of any choice of connection. -/
structure Calculus (k : Atlas (E := E) (B := B) f U V) where
  smoothHom : Forms (Ambient (E := E) (B := B) f)
  oneForms : Forms (TangentForms.Omega01 (E := E) (B := B) f)
  twoForms : Forms (TangentForms.Omega02 (E := E) (B := B) f)
  holSmooth : ∀ O, k.holomorphicHomForms.regular O ≤ smoothHom.regular O
  dbar : DolbeaultData (verticalForms (E := E) (B := B) (f := f) smoothHom) oneForms twoForms
  transitions : HolomorphicFrames.HolomorphicTransitions (E := E)
    (HolomorphicFrames.homFrames k.baseFrame k.totalFrame)
  inverseHol : k.InverseHolomorphic
  coordinateLaw : k.SiteDolbeaultLaw dbar inverseHol
  smoothCoefficients : k.SmoothChartCoefficients (M := smoothHom)
  localOne : GlobalDolbeault.LocalRegularity U oneForms

variable {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

namespace Calculus

abbrev presentation : Theorem35.Presentation (E := E) (B := B) f U V (B × Module.Dual ℂ V) :=
  k.presentation C.smoothHom k.holomorphicHomForms C.holSmooth
    (k.standardRegular C.transitions) C.oneForms C.twoForms C.dbar
    (k.killsHolomorphic_of_law C.dbar C.inverseHol C.coordinateLaw) C.localOne

abbrev resolutionHypotheses := Theorem35.AnalyticHypotheses C.presentation k.holomorphicSequence

/-- A pure connection consists of a smooth (1,0) lift and an independent
smooth (0,1) lift. Conjugating source and target of the latter expresses it
as a complex-linear lift between the same tangent fibers as the first. -/
structure PureConnection where
  oneZero : SmoothConnection (E := E) (B := B) (f := f) C.smoothHom
  conjugateZeroOne : SmoothConnection (E := E) (B := B) (f := f) C.smoothHom

/-- A smooth type-preserving right inverse to the complexified tangent
projection. Smoothness is tested on the two diagonal blocks in the
same smooth Hom sheaf. -/
@[ext] structure SmoothComplexSplitting where
  lift : ∀ x : X, ComplexConnections.PureSplitting (TangentSequence.projection (E := E) (B := B) f x)
  holomorphicBlock_regular : (fun x : (⊤ : Opens X) =>
    (ComplexConnections.holomorphicBlock _ (lift x.val)).val) ∈ C.smoothHom.regular ⊤
  conjugateBlock_regular : (fun x : (⊤ : Opens X) =>
    (ComplexConnections.conjugateBlock _ (lift x.val)).val) ∈ C.smoothHom.regular ⊤

/-- Smooth pure complex connections can be specified either by the
right inverse of the complexified differential or by their two lifts. -/
def pureConnectionEquiv : C.SmoothComplexSplitting ≃ C.PureConnection where
  toFun s :=
    ⟨⟨fun x => ComplexConnections.holomorphicBlock _ (s.lift x), s.holomorphicBlock_regular⟩,
      ⟨fun x => ComplexConnections.conjugateBlock _ (s.lift x), s.conjugateBlock_regular⟩⟩
  invFun n :=
    ⟨fun x => ComplexConnections.ofLifts _ (n.oneZero.lift x) (n.conjugateZeroOne.lift x),
      n.oneZero.regular, n.conjugateZeroOne.regular⟩
  left_inv s := by
    apply SmoothComplexSplitting.ext
    funext x
    exact (ComplexConnections.pureSplittingEquiv _).left_inv (s.lift x)
  right_inv n := by cases n; rfl

/-- The conjugate (0,1) horizontal slope in the common adapted coordinates.
Subtracting this slope in the vertical coframe and adding it in R_A1 yields
the two components used to characterize the curvature. -/
def slope (nabla : C.PureConnection) (i : ι) (x : U.U i) (v : B) : V :=
  (k.totalD i x ((nabla.conjugateZeroOne.lift x.val).val ((k.baseD i x).symm v))).2

/-- A(X), in the actual sheaf cohomology of the tensor coefficient bundle. -/
abbrev extensionClass := k.holomorphicSequence.toTensorH1
  (Theorem35.A C.presentation k.holomorphicSequence k.regularPrecomposition)

/-- The actual global coefficient-valued form, fixed by its chart components. -/
abbrev curvature (nabla : C.PureConnection) : GlobalDolbeault.Closed C.dbar :=
  C.presentation.curvatureForm nabla.oneZero (C.slope nabla)
    (k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients)

/-- The global Dolbeault class is sent to sheaf cohomology by the signed
connecting map of the short Dolbeault resolution, and then to tensor coefficients. -/
abbrev curvatureSheafClass (analysis : C.resolutionHypotheses) (nabla : C.PureConnection) :=
  k.holomorphicSequence.toTensorH1
    (Theorem35.analyticSheafClass C.presentation k.holomorphicSequence k.regularPrecomposition
      analysis (GlobalDolbeault.classOf C.dbar (C.curvature nabla)))

end Calculus

/-- Theorem 3.5 for a pure connection on an adapted holomorphic atlas:
A(X) = [ℛ] in H¹(X, f*Ω_S ⊗ T_{X/S}). -/
theorem theorem_3_5_of_adapted_charts (analysis : C.resolutionHypotheses)
    (nabla : C.PureConnection) : C.extensionClass = C.curvatureSheafClass analysis nabla :=
  Theorem35.theorem_3_5_analytic_tensor C.presentation k.holomorphicSequence
    k.regularPrecomposition analysis nabla.oneZero (C.slope nabla)
    (k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients)

/-- The curvature class for the original type-preserving splitting of the
complexified tangent bundle. -/
abbrev complexSplittingCurvatureClass (analysis : C.resolutionHypotheses)
    (nabla : C.SmoothComplexSplitting) :=
  C.curvatureSheafClass analysis (C.pureConnectionEquiv nabla)

/-- Theorem 3.5 stated with a single smooth splitting of the complexified
tangent projection, preserving its holomorphic and antiholomorphic summands. -/
theorem theorem_3_5_of_complexified_tangent_splitting (analysis : C.resolutionHypotheses)
    (nabla : C.SmoothComplexSplitting) :
    C.extensionClass = complexSplittingCurvatureClass C analysis nabla :=
  theorem_3_5_of_adapted_charts C analysis (C.pureConnectionEquiv nabla)

end NonlinearHodge.PaperGeometry.AdaptedFrames
