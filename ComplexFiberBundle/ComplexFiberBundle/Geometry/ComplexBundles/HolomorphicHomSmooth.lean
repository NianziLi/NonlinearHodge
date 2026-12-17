import ComplexFiberBundle.Geometry.ComplexBundles.SmoothFormModel
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity

/-! # Holomorphic Hom coefficients on the open coordinate domain -/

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

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] in
/-- The matrix of a holomorphic bundle map is genuinely complex
differentiable on the intersection of the chart and section domains. -/
theorem differentiableOn_ambientMatrix (hinv : k.InverseHolomorphic)
    (O : Opens X) (a : Raw Amb O) (ha : a ∈ k.holomorphicHomForms.regular O) (i : ι) :
    DifferentiableOn ℂ (k.ambientMatrix O a i)
      ((k.chart i).target ∩ (k.chart i).symm ⁻¹' (O : Set X)) := by
  classical
  intro z hz
  let e := k.chart i
  let x : O := ⟨e.symm z, hz.2⟩
  have hi : x.val ∈ U.U i := by
    change x.val ∈ (U.U i : Set X)
    rw [← k.source i]
    exact e.map_target hz.1
  have he : k.chart i x.val = z := e.right_inv hz.1
  obtain ⟨g, hg, J, hx, j, u, hj⟩ := ha x i hi
  have dg := hg.comp_of_eq z (he ▸ hinv i ⟨x.val, hi⟩) (by rfl)
  have dg' : DifferentiableAt ℂ (g ∘ e.symm) z :=
    mdifferentiableAt_iff_differentiableAt.mp dg
  apply DifferentiableAt.differentiableWithinAt
  apply dg'.congr_of_eventuallyEq
  have hh := k.eventually_inverse_mem J i hx hi
  rw [he] at hh
  filter_upwards [hh] with w hw
  change k.ambientMatrix O a i w = g ((k.chart i).symm w)
  simp only [ambientMatrix]
  split
  · exact (hj ⟨_, hw⟩).symm
  · rename_i h
    exact (h ⟨j hw, u hw⟩).elim

omit [FiniteDimensional ℂ V] in
/-- The analytic regularity input concerns functions on open normed spaces
alone. All manifold and section-germ changes of coordinates are proved here. -/
theorem smoothHom_of_open_holomorphic (hinv : k.InverseHolomorphic)
    (regularity : ∀ (W : Set (B × V)) (F : B × V → B →L[ℂ] B × V),
      IsOpen W → DifferentiableOn ℂ F W → ContDiffOn ℝ ∞ F W) :
    ∀ O, k.holomorphicHomForms.regular O ≤ k.smoothHomForms.regular O := by
  intro O a ha i x hi
  let e := k.chart i
  have hsrc : x.val ∈ e.source := (k.source i).symm ▸ hi
  have hz : e x.val ∈ e.target ∩ e.symm ⁻¹' (O : Set X) :=
    ⟨e.map_source hsrc, by change e.symm (e x.val) ∈ O; rw [e.left_inv hsrc]; exact x.property⟩
  have hopen := e.isOpen_inter_preimage_symm O.isOpen
  exact (regularity _ _ hopen (k.differentiableOn_ambientMatrix hinv O a ha i)).contDiffAt
    (hopen.mem_nhds hz)

/-- Holomorphic tangent Hom sections are smooth in the full finite-dimensional
complex chart, by real smoothness of holomorphic maps on open sets. -/
theorem holomorphicHom_le_smoothHom (hinv : k.InverseHolomorphic) :
    ∀ O, k.holomorphicHomForms.regular O ≤ k.smoothHomForms.regular O := by
  letI : CompleteSpace (B × V) := FiniteDimensional.complete ℂ _
  exact k.smoothHom_of_open_holomorphic hinv fun W F hW hF =>
    MultiComplexRegularity.differentiableOn_contDiffOn_real hW hF

/-- The adapted calculus requires no external regularity of Hom sections. -/
def holomorphicChartCalculus (two : Forms (TangentForms.Omega02 (E := E) (B := B) f))
    (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) k.smoothHomForms)
      k.smoothOneForms two)
    (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf))
    (law : k.SiteDolbeaultLaw D hinv) : Calculus k :=
  k.smoothChartCalculus two D hinv trans (k.holomorphicHom_le_smoothHom hinv) law

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
