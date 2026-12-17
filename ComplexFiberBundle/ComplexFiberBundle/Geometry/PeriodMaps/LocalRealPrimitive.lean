import ComplexFiberBundle.Geometry.KahlerFibrations.ExactRealPotential
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

noncomputable section
open Filter Set Metric
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- A smooth closed real one-form has local smooth primitives. The same
primitive and neighbourhood work for every chart through a given point. -/
theorem local_real_primitive {a : OneForm n Y} (ha : SmoothCovectorField a)
    (hc : ∀ c : Patch n Y, ∀ z ∈ c.dom, ∀ v w, localExterior (a c) z v w = 0)
    (x : Y) : ∃ u : Y → ℝ, ∀ᶠ y in 𝓝 x, ∀ (c : Patch n Y) z, z ∈ c.dom →
      c.param z = y → ContDiffAt ℝ ∞ (u ∘ c.param) z ∧ fderiv ℝ (u ∘ c.param) z = a c z := by
  obtain ⟨d,hd,hx⟩ := smoothPatchCover (n := n) x
  let p := reader d x
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (d.openDom.mem_nhds (readSpec d hx).1)
  have smooth : ContDiffOn ℝ ∞ (a d) (ball p r) := fun z hz =>
    (ha.1 d hd z (hB hz)).contDiffWithinAt
  have closed (z) (hz : z ∈ ball p r) (v w) :
      fderiv ℝ (a d) z v w = fderiv ℝ (a d) z w v := by
    apply sub_eq_zero.mp
    exact hc d z (hB hz) v w
  obtain ⟨f,hf⟩ := (convex_ball p r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball (smooth.differentiableOn (by simp)) closed
  have regular : ContDiffOn ℝ ∞ f (ball p r) := by
    apply (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mpr
    exact ⟨fun z hz => (hf z hz).differentiableAt.differentiableWithinAt,
      smooth.congr fun z hz => (hf z hz).fderiv⟩
  refine ⟨f ∘ reader d,?_⟩
  filter_upwards [d.openImage.mem_nhds hx,
    (readSpec d hx).2.2.continuousAt (ball_mem_nhds p hr)] with y hy hb
  intro c z hz he
  have hs := allPatchesSmooth c
  have hi : c.param z ∈ chartSet d := he.symm ▸ hy
  have hv : changeParam c d z ∈ ball p r := by
    change reader d (c.param z) ∈ ball p r
    rwa [he]
  have hg : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ (changeParam c d) z :=
    (hd.2.contMDiffAt (d.openImage.mem_nhds hi)).comp z
      (hs.1.contMDiffAt (c.openDom.mem_nhds hz))
  have hj : ContDiffAt ℝ ∞ (changeParam c d) z :=
    (contMDiffAt_iff_contDiffAt.mp hg).restrict_scalars ℝ
  refine ⟨(regular.contDiffAt (isOpen_ball.mem_nhds hv)).comp z hj,?_⟩
  change fderiv ℝ (f ∘ changeParam c d) z = _
  rw [((hf _ hv).comp z (hj.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact ContinuousLinearMap.ext fun v => ha.2 c d hs hd z hz hi v

/-- The kernel of the germwise differential consists of locally
constant functions. -/
theorem locally_constant_of_zero {v : Y → ℝ} {x : Y}
    (hv : ∀ᶠ y in 𝓝 x, ∀ (c : Patch n Y) z, z ∈ c.dom → c.param z = y →
      ContDiffAt ℝ ∞ (v ∘ c.param) z ∧ fderiv ℝ (v ∘ c.param) z = 0) :
    ∀ᶠ y in 𝓝 x, v y = v x := by
  obtain ⟨d,_,hx⟩ := smoothPatchCover (n := n) x
  let p := reader d x
  have hp : p ∈ d.dom := (readSpec d hx).1
  have he : d.param p = x := (readSpec d hx).2.1
  have hh : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (v ∘ d.param) z ∧
      fderiv ℝ (v ∘ d.param) z = 0 := by
    rw [← he] at hv
    filter_upwards [d.openDom.mem_nhds hp, (d.hol p hp).continuousAt.eventually hv] with z hz h
    exact h d z hz rfl
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hh
  have hd : DifferentiableOn ℝ (v ∘ d.param) (ball p r) := fun z hz =>
    ((hB hz).1.differentiableAt (by simp)).differentiableWithinAt
  filter_upwards [d.openImage.mem_nhds hx,
    (readSpec d hx).2.2.continuousAt (ball_mem_nhds p hr)] with y hy hb
  have h := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
    hd (fun _ hz => (hB hz).2) hb (mem_ball_self hr)
  change v (d.param (reader d y)) = v (d.param p) at h
  rwa [(readSpec d hy).2.1,he] at h

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
