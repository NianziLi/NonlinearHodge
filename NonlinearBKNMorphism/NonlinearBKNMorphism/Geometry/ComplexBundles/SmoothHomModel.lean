import NonlinearBKNMorphism.Geometry.AtiyahClass.AdaptedCurvatureImage
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth sections of the tangent Hom bundle in adapted coordinates -/

noncomputable section

open TopologicalSpace Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V)

local notation "Amb" => Ambient (E := E) (B := B) f
local notation "hf" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame

/-- Matrix of an ambient Hom section in an adapted chart; only its germ in
the chart and section domains is used. -/
def ambientMatrix (O : Opens X) (a : Raw Amb O) (i : ι) (z : B × V) : B →L[ℂ] B × V := by
  classical
  let y := (k.chart i).symm z
  exact if h : y ∈ O ∧ y ∈ U.U i then (hf).coord i ⟨y, h.2⟩ (a ⟨y, h.1⟩) else 0

/-- Real smoothness at every interior point in every adapted chart. -/
def SmoothHomOn (O : Opens X) (a : Raw Amb O) : Prop :=
  ∀ i (x : O), x.val ∈ U.U i →
    ContDiffAt ℝ ∞ (k.ambientMatrix O a i) (k.chart i x.val)

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
theorem eventually_inverse_mem (O : Opens X) (i : ι) {x : X} (hx : x ∈ O) (hi : x ∈ U.U i) :
    ∀ᶠ z in 𝓝 (k.chart i x), (k.chart i).symm z ∈ O := by
  have hs : x ∈ (k.chart i).source := (k.source i).symm ▸ hi
  have ht := (k.chart i).map_source hs
  exact ((k.chart i).continuousOn_symm.continuousAt ((k.chart i).open_target.mem_nhds ht))
    (O.isOpen.mem_nhds (((k.chart i).left_inv hs).symm ▸ hx))

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] in
theorem ambientMatrix_restrict {O J : Opens X} (j : J ≤ O) (a : Raw Amb O)
    (i : ι) (x : J) (hi : x.val ∈ U.U i) :
    k.ambientMatrix J (restrictFn j a) i =ᶠ[𝓝 (k.chart i x.val)] k.ambientMatrix O a i := by
  classical
  filter_upwards [k.eventually_inverse_mem J i x.property hi,
    k.eventually_inverse_mem (U.U i) i hi hi] with z hz hu
  simp only [ambientMatrix, dite_eq_left (And.intro hz hu), dite_eq_left (And.intro (j hz) hu)]
  rfl

omit [FiniteDimensional ℂ V] in
theorem smoothHomOn_restrict {O J : Opens X} (j : J ≤ O) (a : Raw Amb O)
    (ha : k.SmoothHomOn O a) : k.SmoothHomOn J (restrictFn j a) :=
  fun i x hi => (ha i ⟨x.val, j x.property⟩ hi).congr_of_eventuallyEq
    (k.ambientMatrix_restrict j a i x hi)

def smoothHomForms : Forms Amb where
  regular O := {
    carrier := {a | k.SmoothHomOn O a}
    zero_mem' := by
      intro i x hx
      have eq : k.ambientMatrix O 0 i = 0 := by
        funext z
        classical
        simp [ambientMatrix]
      rw [eq]
      exact contDiffAt_const
    add_mem' := by
      intro a b ha hb i x hx
      have eq : k.ambientMatrix O (a + b) i = k.ambientMatrix O a i + k.ambientMatrix O b i := by
        funext z
        classical
        simp only [ambientMatrix, Pi.add_apply]
        split <;> simp
      rw [eq]
      exact (ha i x hx).add (hb i x hx)
    smul_mem' := by
      intro c a ha i x hx
      have eq : k.ambientMatrix O (c • a) i = c • k.ambientMatrix O a i := by
        funext z
        classical
        simp only [ambientMatrix, Pi.smul_apply]
        split <;> simp
      rw [eq]
      exact (ha i x hx).const_smul c }
  restrict_mem := k.smoothHomOn_restrict

omit [FiniteDimensional ℂ V] in
theorem smoothHom_local : AnalyticResolution.Local (X := TopCat.of X) k.smoothHomForms := by
  intro O a ha i x hi
  obtain ⟨J, hx, j, hJ⟩ := ha x
  exact (hJ i ⟨x.val,hx⟩ hi).congr_of_eventuallyEq
    (k.ambientMatrix_restrict j a i ⟨x.val,hx⟩ hi).symm

omit [FiniteDimensional ℂ V] in
theorem verticalSmoothHom_local : AnalyticResolution.Local (X := TopCat.of X)
    (verticalForms (E := E) (B := B) (f := f) k.smoothHomForms) := by
  intro O s hs
  apply k.smoothHom_local (toAmbient (E := E) (B := B) (f := f) O s)
  intro x
  obtain ⟨J, hx, j, hJ⟩ := hs x
  exact ⟨J, hx, j, hJ⟩

theorem smoothHom_coordinateMatrices (hinv : k.InverseHolomorphic) :
    k.SmoothCoordinateMatrices (M := k.smoothHomForms) hinv := by
  intro O s i x hi
  exact (s.property i x hi).differentiableAt (by simp)


omit [FiniteDimensional ℂ V] in
/-- A holomorphic endomorphism of the pulled-back base tangent bundle has a
smooth matrix whenever holomorphic ambient Hom sections belong to the smooth
model. Lift locally by the standard splitting and take the first coordinate. -/
theorem smooth_baseMatrix
    (transitions : HolomorphicFrames.HolomorphicTransitions (E := E) (hf))
    (holSmooth : ∀ O, k.holomorphicHomForms.regular O ≤ k.smoothHomForms.regular O)
    (O : Opens X) (q : k.holomorphicSequence.base.sections O) (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    ContDiffAt ℝ ∞ (Calculus.baseMatrix (k := k) O q i) (k.chart i x.val) := by
  classical
  let J := O ⊓ U.U i
  let l : J ≤ O := inf_le_left
  let j : J ≤ U.U i := inf_le_right
  let a := restrict k.holomorphicHomForms j
    (⟨fun y => (k.standardSplitting i y).val, k.standardRegular transitions i⟩ :
      Section k.holomorphicHomForms (U.U i))
  let b := k.holomorphicSequence.base.presheaf.map (homOfLE l).op q
  let t : Raw Amb J := fun y => (a.val y).comp (b.val y)
  have regular : t ∈ k.holomorphicHomForms.regular J :=
    (k.regularPrecomposition.ambient t).2
      (k.regularPrecomposition.precomp J ⟨a.val, (k.regularPrecomposition.ambient _).1 a.property⟩ b)
  have smooth := holSmooth J regular i (⟨x.val,x.property,hi⟩ : J) hi
  let proj := (ContinuousLinearMap.compL ℂ B (B × V) B) (ContinuousLinearMap.fst ℂ B V)
  have hproj : ContDiffAt ℝ ∞ (proj ∘ k.ambientMatrix J t i) (k.chart i x.val) :=
    (proj.restrictScalars ℝ).contDiff.contDiffAt.comp _ smooth
  apply hproj.congr_of_eventuallyEq
  filter_upwards [k.eventually_inverse_mem J i (show x.val ∈ J from ⟨x.property,hi⟩) hi] with z hz
  have hO : (k.chart i).symm z ∈ O := l hz
  have hU : (k.chart i).symm z ∈ U.U i := j hz
  simp only [Calculus.baseMatrix, Function.comp_apply, ambientMatrix,
    dite_eq_left (And.intro hO hU), dite_eq_left (And.intro hz hU)]
  let y : U.U i := ⟨(k.chart i).symm z,hU⟩
  ext w
  change k.baseD i y (q.val ⟨y.val, hO⟩ ((k.baseD i y).symm w)) =
    (k.totalD i y ((k.standardSplitting i y).val (q.val ⟨y.val,hO⟩ ((k.baseD i y).symm w)))).1
  erw [k.standard_coordinates]

omit [FiniteDimensional ℂ V] in
theorem smoothHom_precomp
    (transitions : HolomorphicFrames.HolomorphicTransitions (E := E) (hf))
    (holSmooth : ∀ O, k.holomorphicHomForms.regular O ≤ k.smoothHomForms.regular O)
    (O : Opens X) (a : Section k.smoothHomForms O) (q : k.holomorphicSequence.base.sections O) :
    (fun y : O => (a.val y).comp (q.val y)) ∈ k.smoothHomForms.regular O := by
  intro i x hi
  have eq : k.ambientMatrix O (fun y => (a.val y).comp (q.val y)) i =
      fun z => (k.ambientMatrix O a.val i z).comp (Calculus.baseMatrix (k := k) O q i z) := by
    funext z
    classical
    simp only [ambientMatrix, Calculus.baseMatrix]
    split
    · apply ContinuousLinearMap.ext
      intro w
      simp only [HolomorphicFrames.homFrames_apply, ContinuousLinearMap.comp_apply,
        LinearMap.comp_apply, LinearEquiv.symm_apply_apply]
    · simp
  rw [eq]
  have hc : ContDiff ℂ ∞ (fun y : (B →L[ℂ] B × V) × (B →L[ℂ] B) => y.1.comp y.2) :=
    isBoundedBilinearMap_comp.contDiff
  exact (hc.restrict_scalars ℝ).comp₂_contDiffAt (a.property i x hi)
    (k.smooth_baseMatrix transitions holSmooth O q i x hi)

theorem smoothHom_chartCoefficients (hinv : k.InverseHolomorphic) :
    k.SmoothChartCoefficients (M := k.smoothHomForms) := by
  intro i s x a
  have hd := k.smoothHom_coordinateMatrices hinv (U.U i) s i x x.property
  have hcomp := (((k.tests hinv).component i a).differentiableAt.restrictScalars ℝ).comp _ hd
  rw [component_coordinateMatrix] at hcomp
  exact hcomp.congr_of_eventuallyEq (k.coefficient_germ hinv i s x a).symm

/-- For a calculus using the smooth matrix model, locality of one-forms is
the remaining field of the image-analysis interface. -/
def smoothHom_imageAnalysis (C : Calculus k) (hM : C.smoothHom = k.smoothHomForms)
    (localOne : AnalyticResolution.Local (X := TopCat.of X) C.oneForms) : C.ImageAnalysis where
  localSmooth := by rw [hM]; exact k.verticalSmoothHom_local
  localOne := localOne
  smoothMatrix := by rw [hM]; exact k.smoothHom_coordinateMatrices C.inverseHol
  precomp_smooth := by
    rw [hM]
    exact k.smoothHom_precomp C.transitions (hM ▸ C.holSmooth)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
