import Mathlib.Analysis.Calculus.ContDiff.Convolution
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexMollifier
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAverage
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexMean
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexModel

/-! # Real smoothness of holomorphic functions of several complex variables -/

noncomputable section
open Filter MeasureTheory Metric Set Complex
open scoped Convolution ContDiff Topology
set_option maxHeartbeats 1000000

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [realF : NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F]

/-- Near every interior point, the restriction of a holomorphic map equals
a smooth convolution of a continuous cutoff with a compact radial kernel. -/
theorem contDiffOn_inner_model [InnerProductSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {f : E → F} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    ContDiffOn ℝ ∞ f Ω := by
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  let r := ε / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have houter : closedBall x (2*(2*r)) ⊆ Ω :=
    (closedBall_subset_ball (by dsimp [r]; linarith : 2*(2*r) < ε)).trans hεΩ
  obtain ⟨g, hg, hgc, heq⟩ := exists_compact_cutoff hΩ f hf.continuousOn x
    (by linarith : 0 < 2*r) houter
  obtain ⟨κ, hκ, hκc, hκs, hκr, hκu⟩ := exists_radial_kernel (E := E) volume hr
  have hdiff : DifferentiableOn ℂ g (closedBall x (2*r)) :=
    (hf.mono ((closedBall_subset_closedBall (by linarith : 2*r ≤ 2*(2*r))).trans houter)).congr heq
  let u : E → F := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  letI : (volume : Measure E).IsNegInvariant := ⟨(LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq⟩
  have smooth : ContDiff ℝ ∞ u := hκc.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hκ (hg.locallyIntegrable)
  apply ContDiffAt.contDiffWithinAt
  apply smooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : x ∈ ball x r)] with y hy
  have hy' : dist y x < r := hy
  have gy : g y = f y := heq (by change dist y x ≤ 2*r; linarith)
  rw [← gy]
  symm
  apply radial_reproduce κ g y hκ.continuous hκc hκr hκu hg
  intro w hw
  have hw' : ‖w‖ < r := mem_ball_zero_iff.mp (hκs hw)
  have disk (z : ℂ) (hz : ‖z‖ ≤ 1) : y + z • (-w) ∈ closedBall x (2*r) := by
    change dist (y + z • (-w)) x ≤ 2*r
    refine (dist_triangle _ y x).trans ?_
    rw [dist_eq_norm (y + z • (-w)) y, add_sub_cancel_left, norm_smul, norm_neg]
    have := mul_le_mul_of_nonneg_right hz (norm_nonneg w)
    linarith
  have hreal : realF = @NormedSpace.complexToReal F _ _ := by
    have he : realF.toModule = (@NormedSpace.complexToReal F _ _).toModule :=
      Module.ext' _ _ (fun r v => RCLike.real_smul_eq_coe_smul (K := ℂ) r v)
    exact (show ∀ a b : NormedSpace ℝ F, a.toModule = b.toModule → a = b by
      intro a b e
      cases a
      cases b
      congr 1) _ _ he
  have mean := MultiComplex.affineLine_mean hdiff y (-w) disk
  rw [← hreal] at mean
  simpa only [smul_neg, ← sub_eq_add_neg, RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
    mean

/-- A complex differentiable map on an open set of a finite-dimensional
complex normed space is infinitely real differentiable. -/
theorem differentiableOn_contDiffOn_real [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} {f : E → F} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    ContDiffOn ℝ ∞ f Ω := by
  apply of_euclidean_model _ hΩ hf
  intro n g V hV hg
  letI := InnerProductSpace.rclikeToReal ℂ (EuclideanSpace ℂ (Fin n))
  letI : MeasurableSpace (EuclideanSpace ℂ (Fin n)) := borel _
  letI : BorelSpace (EuclideanSpace ℂ (Fin n)) := ⟨rfl⟩
  exact contDiffOn_inner_model hV hg

/-- The local form used to pass holomorphic matrix entries to smooth
sections in arbitrary finite-dimensional complex coordinates. -/
theorem contDiffAt_of_eventually_differentiableAt [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] {f : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hUx, hx⟩ := _root_.mem_nhds_iff.mp h
  exact (differentiableOn_contDiffOn_real hUx (fun z hz => (hU hz).differentiableWithinAt)).contDiffAt
    (hUx.mem_nhds hx)

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
