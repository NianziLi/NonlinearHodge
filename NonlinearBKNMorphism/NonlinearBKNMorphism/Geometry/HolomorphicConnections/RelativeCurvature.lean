import NonlinearBKNMorphism.Geometry.AtiyahClass.AdaptedChartComparison

/-!
# Mixed curvature of the canonical Dolbeault lift

In adapted holomorphic coordinates the canonical lift of a constant base
(0,1) field is the constant horizontal lift. Thus the mixed bracket, in
antiholomorphic-first order, is the base antiholomorphic derivative of the
vertical coefficient of the (1,0) lift. Here the resulting tensor is
constructed with both covariant arguments on the base. Its pullback is
proved to be the global curvature representative of Proposition 2.27.
-/

noncomputable section

open scoped Manifold NonlinearHodge.PaperGeometry.Theorem35
open CategoryTheory

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus

open CoverDolbeault SplittingCochains TangentForms

universe u

variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

abbrev correctionCochain (nabla : C.PureConnection) :=
  correction C.presentation.holSmooth C.presentation.sigma nabla.oneZero

/-- The coefficient of the vertical correction, in true adapted coordinates. -/
abbrev gamma (nabla : C.PureConnection) (i : ι) (a : B × Module.Dual ℂ V) :
    B × V → ℂ :=
  k.frames.coefficient i (C.correctionCochain nabla i) a

/-- The coordinate condition for the pure (1,0) lift to be relatively
holomorphic. This is the vanishing of its projected vertical mixed bracket. -/
def RelativelyHolomorphic (nabla : C.PureConnection) : Prop :=
  ∀ i (x : U.U i) a,
    let p := k.chart i x.val
    DifferentiableAt ℂ (fun z => C.gamma nabla i a (p.1, z)) p.2

/-- The coefficient of the mixed bracket against the canonical horizontal
(0,1) lift, which is constant in an adapted holomorphic chart. -/
def canonicalMixedCoefficient (nabla : C.PureConnection)
    (i : ι) (x : U.U i) (a : B × Module.Dual ℂ V) (v : B) : ℂ :=
  let p := k.chart i x.val
  LocalDolbeault.dbar (fun s => C.gamma nabla i a (s, p.2)) p.1 v

theorem curvature_component_of_relative (nabla : C.PureConnection)
    (h : C.RelativelyHolomorphic nabla) (i : ι) (x : U.U i)
    (a : B × Module.Dual ℂ V) (v : B × V) :
    k.frames.form i x a v ((C.curvature nabla).val.val ⟨x.val, trivial⟩) =
      C.canonicalMixedCoefficient nabla i x a v.1 := by
  have hc := C.presentation.curvatureForm_spec nabla.oneZero (C.slope nabla)
    (k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients)
  have he := hc i x a v
  change k.frames.form i x a v ((C.curvature nabla).val.val ⟨x.val, trivial⟩) =
    CurvatureComponents.coefficientCurvature (C.gamma nabla i a) (k.chart i x.val)
      (C.slope nabla i x) v at he
  exact he.trans (CurvatureComponents.coefficientCurvature_relative
    (h i x a) (C.slope nabla i x) v).2

local notation "df" => TangentSequence.projection (E := E) (B := B) f
local notation "K" => TangentSequence.Coefficient (E := E) (B := B) f

/-- Pull back the antiholomorphic covariant argument of a mixed tensor. -/
def pullMixed {x : X} (F : AntiOne (TangentSpace 𝓘(ℂ,B) (f x)) (K x)) :
    Omega01 (E := E) (B := B) f x :=
  F.comp (df x)

theorem curvature_annihilates_vertical (nabla : C.PureConnection)
    (h : C.RelativelyHolomorphic nabla) (x : X) (v : E) (hv : df x v = 0) :
    (C.curvature nabla).val.val ⟨x, trivial⟩ v = 0 := by
  obtain ⟨i, hi⟩ := U.covers x
  let y : U.U i := ⟨x, hi⟩
  apply k.coefficient_ext i y
  intro a
  have hbase : (k.totalD i y v).1 = 0 := by
    erw [k.base_block, hv, map_zero]
  have hval := C.curvature_component_of_relative nabla h i y a (k.totalD i y v)
  unfold canonicalMixedCoefficient at hval
  rw [hbase, map_zero] at hval
  change k.coefficientEval i y a
    ((C.curvature nabla).val.val ⟨x, trivial⟩ ((k.totalD i y).symm (k.totalD i y v))) = 0 at hval
  simpa using hval

/-- Mixed curvature as a global tensor with both covariant directions on
the base. The antiholomorphic direction can be lifted by any right inverse:
the difference of two lifts lies in the kernel just computed. -/
def mixedCurvature (nabla : C.PureConnection) (x : X) :
    AntiOne (TangentSpace 𝓘(ℂ,B) (f x)) (K x) :=
  ((C.curvature nabla).val.val ⟨x, trivial⟩).comp (nabla.oneZero.lift x).val

theorem pullMixed_mixedCurvature (nabla : C.PureConnection)
    (h : C.RelativelyHolomorphic nabla) (x : X) :
    pullMixed (C.mixedCurvature nabla x) = (C.curvature nabla).val.val ⟨x, trivial⟩ := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  change (C.curvature nabla).val.val ⟨x, trivial⟩ ((nabla.oneZero.lift x).val (df x v)) -
    (C.curvature nabla).val.val ⟨x, trivial⟩ v = 0
  rw [← map_sub]
  apply C.curvature_annihilates_vertical nabla h x
  rw [map_sub, (nabla.oneZero.lift x).property, sub_self]

/-- Any base-valued tensor with these coordinate coefficients is the mixed
curvature. Testing all adapted chart components proves both existence and
independence of the lift used in its construction. -/
theorem mixedCurvature_coordinate (nabla : C.PureConnection)
    (h : C.RelativelyHolomorphic nabla) (i : ι) (x : U.U i)
    (a : B × Module.Dual ℂ V) (v : B) :
    k.coefficientEval i x a (C.mixedCurvature nabla x.val ((k.baseD i x).symm v)) =
      C.canonicalMixedCoefficient nabla i x a v := by
  have hp : df x.val ((k.totalD i x).symm (v, 0)) = (k.baseD i x).symm v := by
    apply (k.baseD i x).injective
    rw [← k.base_block, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hw := congrArg
    (fun F : Omega01 (E := E) (B := B) f x.val => F ((k.totalD i x).symm (v, 0)))
    (C.pullMixed_mixedCurvature nabla h x.val)
  change C.mixedCurvature nabla x.val (df x.val ((k.totalD i x).symm (v, 0))) =
    (C.curvature nabla).val.val ⟨x.val, trivial⟩ ((k.totalD i x).symm (v, 0)) at hw
  rw [hp] at hw
  rw [hw]
  exact C.curvature_component_of_relative nabla h i x a (v, 0)

/-- The pulled-back mixed curvature is a regular closed Dolbeault form. -/
def mixedRepresentative (nabla : C.PureConnection) (h : C.RelativelyHolomorphic nabla) :
    GlobalDolbeault.Closed C.dbar :=
  by
    let r (x : (⊤ : TopologicalSpace.Opens X)) := pullMixed (C.mixedCurvature nabla x.val)
    have eq : r = (C.curvature nabla).val.val :=
      funext (fun x => C.pullMixed_mixedCurvature nabla h x.val)
    have regular : r ∈ C.oneForms.regular ⊤ := by rw [eq]; exact (C.curvature nabla).val.property
    let R : Section C.oneForms ⊤ := ⟨r, regular⟩
    have hR : R = (C.curvature nabla).val := Subtype.ext eq
    exact ⟨R, by rw [hR]; exact (C.curvature nabla).property⟩

theorem mixedRepresentative_eq_curvature (nabla : C.PureConnection)
    (h : C.RelativelyHolomorphic nabla) : C.mixedRepresentative nabla h = C.curvature nabla :=
  Subtype.ext (Subtype.ext (funext (fun x => C.pullMixed_mixedCurvature nabla h x.val)))

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- The last assertion of Theorem 3.5, using the closed mixed representative
whose coefficients are the mixed bracket of the canonical Dolbeault lift. -/
theorem extension_eq_mixedCurvature (analysis : C.resolutionHypotheses)
    (nabla : C.PureConnection) (h : C.RelativelyHolomorphic nabla) :
    C.extensionClass = k.holomorphicSequence.toTensorH1
      (Theorem35.analyticSheafClass C.presentation k.holomorphicSequence
        k.regularPrecomposition analysis
        (GlobalDolbeault.classOf C.dbar (C.mixedRepresentative nabla h))) := by
  rw [C.mixedRepresentative_eq_curvature nabla h]
  exact theorem_3_5_of_adapted_charts C analysis nabla

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
