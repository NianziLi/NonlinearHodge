import ComplexFiberBundle.Geometry.ChernConnections.ChernSmoothFrame
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Recovering smooth Chern coefficients from evaluation of vector fields -/

noncomputable section

open Complex Filter Set
open scoped BigOperators ContDiff Topology Manifold

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

section LinearTests

variable {A E H F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

/-- Scalar observations that separate a finite-dimensional vector space
determine the smoothness of every linear functional of a family in it. -/
theorem contMDiffOn_of_linear_tests
    (test : ι → Module.Dual ℝ F)
    (separates : ∀ w, (∀ i, test i w = 0) → w = 0)
    {v : A → F} {U : Set A}
    (smooth : ∀ i, ContMDiffOn J 𝓘(ℝ,ℝ) ∞ (fun a => test i (v a)) U)
    (L : Module.Dual ℝ F) : ContMDiffOn J 𝓘(ℝ,ℝ) ∞ (fun a => L (v a)) U := by
  let good : Submodule ℝ (Module.Dual ℝ F) :=
    { carrier := {L | ContMDiffOn J 𝓘(ℝ,ℝ) ∞ (fun a => L (v a)) U}
      zero_mem' := contMDiffOn_const
      add_mem' := fun hL hM => ContMDiffOn.add hL hM
      smul_mem' := fun c _ hL =>
        (contMDiffOn_const : ContMDiffOn J 𝓘(ℝ,ℝ) ∞ (fun _ => c) U).smul hL }
  have test_mem : Submodule.span ℝ (Set.range test) ≤ good :=
    Submodule.span_le.mpr (fun _ ⟨i, hi⟩ => hi ▸ smooth i)
  apply test_mem
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro a ha
  have h : a = 0 := separates a (fun i => ((Submodule.mem_iInf _).mp ha i : _))
  rw [h]
  exact map_zero L

end LinearTests

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0)

private def fieldTest (j : V × (V →L[ℝ] ℝ)) : Module.Dual ℝ (ComplexSpan K) :=
  j.2.toLinearMap.comp ((LinearMap.proj j.1).comp (ComplexSpan K).subtype)

private theorem fieldTests_separate_on [FiniteDimensional ℂ V] [FiniteDimensional ℝ V]
    (hol : ∀ a : K, Differentiable ℂ a.val)
    {W : Set V} (hW : IsOpen W) (hne : W.Nonempty)
    (w : ComplexSpan K) (zeroes : ∀ j : W × (V →L[ℝ] ℝ), fieldTest (j.1.val,j.2) w = 0) :
    w = 0 := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  obtain ⟨z₀, hz₀⟩ := hne
  have hzero : ∀ᶠ z in 𝓝 z₀, w.val z = 0 := by
    filter_upwards [hW.mem_nhds hz₀] with z hz
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro L
    exact zeroes (⟨z,hz⟩, LinearMap.toContinuousLinearMap L)
  have hhol : AnalyticOnNhd ℂ w.val Set.univ :=
    MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ
      (span_holomorphic hol w).differentiableOn
  exact Subtype.ext (hhol.eq_of_eventuallyEq analyticOnNhd_const hzero)

/-- Construct a smooth frame expression from the joint evaluation of
the prescribed coefficient on an open chart target. Scalar evaluations
on any open fiber patch detect its real and imaginary coordinates. -/
def SmoothFrameCoefficients.of_joint_evaluation [FiniteDimensional ℝ K] [FiniteDimensional ℂ V]
    {D : OperatorCoefficients B K} {U : Set (B × V)} (hU : IsOpen U)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (eval : ContDiffOn ℝ ∞ (fun t : (B × V) × B => D.field t.1.1 (toConj t.2) t.1.2)
      (U ×ˢ Set.univ)) :
    SmoothFrameCoefficients direct D U := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  letI : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  letI : FiniteDimensional ℝ (ComplexSpan K) := (split K direct).finiteDimensional
  let e := Module.finBasis ℝ K
  let extractReal := (LinearMap.fst ℝ K K).comp (split K direct).symm.toLinearMap
  let extractImag := (LinearMap.snd ℝ K K).comp (split K direct).symm.toLinearMap
  let value (t : B × B) := spanValue D t.1 t.2
  let proj : (B × V) × B → B × B := fun z => (z.1.1,z.2)
  have dproj : ContDiff ℝ ∞ proj :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have observe (L : Module.Dual ℝ (ComplexSpan K)) :
      ContDiffOn ℝ ∞ (fun t => L (value (proj t))) (U ×ˢ Set.univ) := by
    rintro ⟨⟨s,z⟩,b⟩ hp
    obtain ⟨O,W,hO,hs,hW,hz,hsub⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hp.1)
    let F := W × (V →L[ℝ] ℝ)
    let test (j : F) : Module.Dual ℝ (ComplexSpan K) := fieldTest (j.1.val,j.2)
    have testSmooth (j : F) : ContDiffOn ℝ ∞ (fun t => test j (value t))
        (O ×ˢ Set.univ) := by
      let incl : B × B → (B × V) × B := fun t => ((t.1,j.1.val),t.2)
      have d : ContDiff ℝ ∞ incl := (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
      have m : MapsTo incl (O ×ˢ Set.univ) (U ×ˢ Set.univ) :=
        fun t ht => ⟨hsub ⟨ht.1,j.1.property⟩,ht.2⟩
      have hObs := eval.comp d.contDiffOn m
      exact j.2.contDiff.contDiffOn.comp hObs (Set.mapsTo_univ _ _)
    have hsmooth := (contMDiffOn_of_linear_tests test (fieldTests_separate_on hol hW ⟨z,hz⟩)
      (fun j => (testSmooth j).contMDiffOn) L).contDiffOn
    have hsmall := hsmooth.comp dproj.contDiffOn
      (show MapsTo proj ((O ×ˢ W) ×ˢ Set.univ) (O ×ˢ Set.univ) from
        fun t ht => ⟨ht.1.1,ht.2⟩)
    exact (hsmall.contDiffAt (((hO.prod hW).prod isOpen_univ).mem_nhds
      ⟨⟨hs,hz⟩,Set.mem_univ b⟩)).contDiffWithinAt
  refine
    { size := Module.finrank ℝ K
      field := e
      smoothField := ?_
      reCoeff := fun j t => e.coord j (extractReal (value t))
      imCoeff := fun j t => e.coord j (extractImag (value t))
      reSmooth := fun j => observe ((e.coord j).comp extractReal)
      imSmooth := fun j => observe ((e.coord j).comp extractImag)
      expansion := ?_ }
  · intro j
    have h := MultiComplexRegularity.differentiableOn_contDiffOn_complex isOpen_univ
      (hol (e j)).differentiableOn
    exact (contDiffOn_univ.mp h).restrict_scalars ℝ
  · intro p _ b
    change value (p.1,b) = split K direct
      (∑ j, e.repr (extractReal (value (p.1,b))) j • e j,
       ∑ j, e.repr (extractImag (value (p.1,b))) j • e j)
    rw [e.sum_repr, e.sum_repr]
    exact ((split K direct).apply_symm_apply (value (p.1,b))).symm

end NonlinearHodge.PaperGeometry.ChernConnection
