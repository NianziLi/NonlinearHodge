import ComplexFiberBundle.Geometry.AtiyahClass.CurvatureTransgression
import ComplexFiberBundle.Geometry.AtiyahClass.AdaptedCurvatureImage
import ComplexFiberBundle.Cohomology.KodairaSpencer.KodairaSpencer

/-! # Global primitives, holomorphic splittings and the mixed curvature class -/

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

local notation "law" => k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients

/-- A smooth lift is holomorphic exactly when its curvature representative
vanishes. Only the degree-zero coordinate kernel criterion enters here. -/
theorem curvature_zero_iff_holomorphic
    (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol)
    (n : C.PureConnection) :
    C.curvature n = 0 ↔
      k.holomorphicSequence.ambient.pred (U := ⊤) (fun x => (n.oneZero.lift x.val).val) := by
  let p := C.presentation
  let γ := correction p.holSmooth p.sigma n.oneZero
  have spec := p.frames.toCover_of_represents law (p.curvatureForm_spec n.oneZero (C.slope n) law)
  constructor
  · intro h
    apply k.holomorphicSequence.ambient.locality
    intro x
    obtain ⟨i, hi⟩ := U.covers x.val
    refine ⟨U.U i, hi, homOfLE le_top, ?_⟩
    have hd : C.dbar.d0 (U.U i) (γ i) = 0 := by
      have he := congrFun spec i
      change C.dbar.d0 (U.U i) (γ i) = restrict C.oneForms _ (C.curvature n).val at he
      rw [h] at he
      exact he.trans (map_zero _)
    have hv := k.holomorphic_of_dbar C.inverseHol C.dbar C.coordinateLaw smooth _ (γ i) hd
    have hsum := (p.holHom.regular (U.U i)).add_mem
      (show toAmbient (E := E) (B := B) (f := f) _ (γ i).val ∈ p.holHom.regular _ from hv)
      (p.sigma.regular i)
    convert! hsum using 1
    funext y
    apply LinearMap.ext
    intro b
    exact (sub_add_cancel ((n.oneZero.lift y.val).val b) ((p.sigma.lift i y).val b)).symm
  · intro h
    apply Subtype.ext
    apply GlobalDolbeault.toCover_injective U C.oneForms
    funext i
    have he := congrFun spec i
    have hc : toAmbient (E := E) (B := B) (f := f) _ (γ i).val ∈ p.holHom.regular _ :=
      (p.holHom.regular _).sub_mem
        (p.holHom.restrict_mem (show U.U i ≤ ⊤ from le_top)
          (fun x : (⊤ : Opens X) => (n.oneZero.lift x.val).val)
          ((k.regularPrecomposition.ambient _).2 h)) (p.sigma.regular i)
    exact he.symm.trans (p.holKernel _ (γ i) hc)

/-- Vanishing in the global Dolbeault quotient amounts to a holomorphic
splitting of df. A global primitive adjusts the given horizontal lift. -/
theorem global_curvature_exact_iff_splitting
    (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol)
    (n : C.PureConnection) :
    (∃ t : Section P ⊤, C.dbar.d0 ⊤ t = (C.curvature n).val) ↔
      k.holomorphicSequence.HasGlobalSplitting := by
  let p := C.presentation
  constructor
  · rintro ⟨t, ht⟩
    let m : C.PureConnection := ⟨p.translateConnection n.oneZero (-t), n.conjugateZeroOne⟩
    have tr := p.curvature_transgression n.oneZero m.oneZero (C.slope n) (C.slope m) law
    change p.dbar.d0 ⊤ (p.connectionDifference n.oneZero (p.translateConnection n.oneZero (-t))) =
      (C.curvature m).val - (C.curvature n).val at tr
    erw [p.difference_translateConnection] at tr
    have tr' := ((C.dbar.d0 ⊤).map_neg t).symm.trans tr
    have hz : C.curvature m = 0 := by
      apply Subtype.ext
      change (C.curvature m).val = 0
      rw [ht] at tr'
      exact (sub_left_inj.mp ((zero_sub (C.curvature n).val).trans tr')).symm
    exact ⟨m.oneZero.lift, (C.curvature_zero_iff_holomorphic smooth m).1 hz⟩
  · rintro ⟨σ, hol⟩
    let m : C.PureConnection := ⟨⟨σ, C.holSmooth ⊤ hol⟩, n.conjugateZeroOne⟩
    have hz := (C.curvature_zero_iff_holomorphic smooth m).2 hol
    refine ⟨p.connectionDifference m.oneZero n.oneZero, ?_⟩
    have tr := p.curvature_transgression m.oneZero n.oneZero (C.slope m) (C.slope n) law
    change _ = (C.curvature n).val - (C.curvature m).val at tr
    simpa only [hz, Submodule.coe_zero, sub_zero] using! tr

/-- The introduction's obstruction and Kodaira–Spencer assertions using
the image of the differential, without local solvability in degree one. -/
theorem theorem_1_1_image (h : C.ImageAnalysis) (n : C.PureConnection) :
    C.extensionClass = C.curvatureClassViaImage h n ∧
      (∀ rel : C.RelativelyHolomorphic n,
        (∀ (s : S) (x : Atlas.Fiber f s) (v : TangentSpace 𝓘(ℂ,B) s),
          C.kodairaSpencerAt s x v = 0) ∧
        C.curvature n = C.mixedRepresentative n rel) :=
  ⟨C.theorem_3_5_image h n, fun rel =>
    ⟨fun s x v => C.kodairaSpencerAt_eq_zero s x h.smoothMatrix n rel v,
     (C.mixedRepresentative_eq_curvature n rel).symm⟩⟩

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
