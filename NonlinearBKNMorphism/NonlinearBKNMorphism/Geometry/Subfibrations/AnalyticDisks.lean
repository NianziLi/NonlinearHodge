import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Coordinate disks on a Riemann surface

The defining inequality of a disk compactly contained in a chart can be
expressed in any other chart by a real analytic function with nonvanishing
first derivative.  Away from the boundary an affine function suffices.
-/

noncomputable section

open Set Filter Metric
open scoped Topology Manifold ContDiff

namespace NonlinearBKNMorphism.Subexamples.MultiSection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The open coordinate disk of radius `r` centered at `s`. -/
def coordDisk (s : S) (r : ℝ) : Set S :=
  (chartAt ℂ s).symm '' ball (chartAt ℂ s s) r

theorem isOpen_coordDisk (s : S) (r : ℝ)
    (hs : closedBall (chartAt ℂ s s) r ⊆ (chartAt ℂ s).target) :
    IsOpen (coordDisk s r) :=
  (chartAt ℂ s).isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans hs)

theorem mem_coordDisk_iff (s : S) (r : ℝ)
    (hs : closedBall (chartAt ℂ s s) r ⊆ (chartAt ℂ s).target) {x : S} :
    x ∈ coordDisk s r ↔ x ∈ (chartAt ℂ s).source ∧
      ‖chartAt ℂ s x - chartAt ℂ s s‖ < r := by
  rw [coordDisk, (chartAt ℂ s).symm_image_eq_source_inter_preimage
    (ball_subset_closedBall.trans hs)]
  simp only [mem_inter_iff, mem_preimage, mem_ball, dist_eq_norm]

variable [IsManifold 𝓘(ℂ, ℂ) 1 S]

private theorem overlap_analytic (s t : S) {z : ℂ}
    (hz : z ∈ (chartAt ℂ t).target) (hs : (chartAt ℂ t).symm z ∈ (chartAt ℂ s).source) :
    AnalyticAt ℝ (chartAt ℂ s ∘ (chartAt ℂ t).symm) z := by
  have hd := contDiffOn_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := 1) s t
  rw [ext_coord_change_source] at hd
  let u := (chartAt ℂ t).symm.trans (chartAt ℂ s)
  change ContDiffOn ℂ 1 (chartAt ℂ s ∘ (chartAt ℂ t).symm) (id '' u.source) at hd
  rw [image_id] at hd
  have h := (hd.differentiableOn one_ne_zero).analyticAt (u.open_source.mem_nhds
    (show z ∈ u.source from ⟨hz, hs⟩))
  exact h.restrictScalars (𝕜 := ℝ)

/-- Pull the derivative back along an inverse chart, to test it in the radial direction. -/
private theorem radial_regular {f : ℝ × ℝ → ℂ} {g : ℂ → ℝ × ℝ} {p : ℝ × ℝ}
    (hf : AnalyticAt ℝ f p) (hg : DifferentiableAt ℝ g (f p)) (hgp : g (f p) = p)
    (hfg : f ∘ g =ᶠ[𝓝 (f p)] id) {a : ℂ} (ha : 0 < ‖f p - a‖) (r : ℝ) :
    fderiv ℝ (fun q => r ^ 2 - ‖f q - a‖ ^ 2) p ≠ 0 := by
  have hright : (fderiv ℝ f p).comp (fderiv ℝ g (f p)) = ContinuousLinearMap.id ℝ ℂ := by
    have hu := hfg.fderiv_eq (𝕜 := ℝ)
    have hd : DifferentiableAt ℝ f (g (f p)) := by rw [hgp]; exact hf.differentiableAt
    rw [fderiv_comp (f p) hd hg, hgp, fderiv_id] at hu
    exact hu
  let v := fderiv ℝ g (f p) (f p - a)
  have hv : fderiv ℝ f p v = f p - a :=
    DFunLike.congr_fun hright (f p - a)
  intro h
  rw [((hf.differentiableAt.hasFDerivAt.sub_const a).norm_sq.const_sub (r ^ 2)).fderiv] at h
  have hw := DFunLike.congr_fun h v
  change -((2 : ℕ) • inner ℝ (f p - a) (fderiv ℝ f p v)) = 0 at hw
  rw [hv, real_inner_self_eq_norm_sq, two_smul] at hw
  nlinarith

private theorem affine_regular (p : ℝ × ℝ) (c : ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => q.1 - c) p ∧
      fderiv ℝ (fun q : ℝ × ℝ => q.1 - c) p ≠ 0 := by
  have hd : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  refine ⟨analyticAt_fst.sub analyticAt_const, ?_⟩
  rw [(hd.sub_const c).fderiv]
  intro h
  exact one_ne_zero (DFunLike.congr_fun h (1, 0))

/-- Every coordinate disk whose closure stays inside its chart is locally
a single regular analytic inequality in any other real coordinate plane. -/
theorem coord_disk_local [T2Space S] (s t : S) (r : ℝ) (hr : 0 < r)
    (hs : closedBall (chartAt ℂ s s) r ⊆ (chartAt ℂ s).target)
    (p : ℝ × ℝ) (hp : Complex.equivRealProdCLM.symm p ∈ (chartAt ℂ t).target) :
    ∃ F : ℝ × ℝ → ℝ, AnalyticAt ℝ F p ∧ fderiv ℝ F p ≠ 0 ∧
      ∀ᶠ q in 𝓝 p, ((chartAt ℂ t).symm (Complex.equivRealProdCLM.symm q) ∈
        coordDisk s r ↔ 0 < F q) := by
  let e := Complex.equivRealProdCLM
  let φ := (chartAt ℂ t).symm ∘ e.symm
  have hc : ContinuousAt φ p :=
    ((chartAt ℂ t).symm.continuousAt hp).comp e.symm.continuous.continuousAt
  by_cases hx : φ p ∈ coordDisk s r
  · obtain ⟨ha, hd⟩ := affine_regular p (p.1 - 1)
    refine ⟨_, ha, hd, ?_⟩
    have hu := hc.eventually ((isOpen_coordDisk s r hs).eventually_mem hx)
    have hv := (continuous_fst.continuousAt (x := p)).eventually
      (Ioi_mem_nhds (show p.1 - 1 < p.1 by linarith))
    filter_upwards [hu, hv] with q hq h
    exact iff_of_true hq (sub_pos.mpr h)
  by_cases hsrc : φ p ∈ (chartAt ℂ s).source
  · let f : ℝ × ℝ → ℂ := chartAt ℂ s ∘ φ
    let g : ℂ → ℝ × ℝ := e ∘ chartAt ℂ t ∘ (chartAt ℂ s).symm
    have hf : AnalyticAt ℝ f p := (overlap_analytic s t hp hsrc).comp
      (e.symm.toContinuousLinearMap.analyticAt p)
    have hfp : f p ∈ (chartAt ℂ s).target := (chartAt ℂ s).map_source hsrc
    have hleft : (chartAt ℂ s).symm (f p) = φ p := (chartAt ℂ s).left_inv hsrc
    have ht : (chartAt ℂ s).symm (f p) ∈ (chartAt ℂ t).source := by
      rw [hleft]
      exact (chartAt ℂ t).map_target hp
    have hg : AnalyticAt ℝ g (f p) := (e.toContinuousLinearMap.analyticAt _).comp
      (overlap_analytic t s hfp ht)
    have hgp : g (f p) = p := by
      change e (chartAt ℂ t ((chartAt ℂ s).symm (f p))) = p
      rw [hleft]
      exact (congrArg e ((chartAt ℂ t).right_inv hp)).trans (e.apply_symm_apply p)
    have hfg : f ∘ g =ᶠ[𝓝 (f p)] id := by
      have hu := ((chartAt ℂ s).symm.continuousAt hfp).eventually
        ((chartAt ℂ t).open_source.eventually_mem ht)
      filter_upwards [hu, (chartAt ℂ s).open_target.mem_nhds hfp] with z hz h
      simp only [f, g, φ, Function.comp_apply, e.symm_apply_apply,
        (chartAt ℂ t).left_inv hz, (chartAt ℂ s).right_inv h, id_eq]
    let a := chartAt ℂ s s
    have ha : 0 < ‖f p - a‖ := hr.trans_le (le_of_not_gt fun h =>
      hx ((mem_coordDisk_iff s r hs).mpr ⟨hsrc, h⟩))
    refine ⟨fun q => r ^ 2 - ‖f q - a‖ ^ 2, ?_,
      radial_regular hf hg.differentiableAt hgp hfg ha r, ?_⟩
    · apply ContDiffAt.analyticAt
      exact contDiffAt_const.sub ((hf.contDiffAt.sub contDiffAt_const).norm_sq ℝ)
    · filter_upwards [hc.eventually ((chartAt ℂ s).open_source.eventually_mem hsrc)] with q hq
      change φ q ∈ coordDisk s r ↔ 0 < r ^ 2 - ‖f q - a‖ ^ 2
      rw [mem_coordDisk_iff s r hs, and_iff_right hq, sub_pos]
      exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm
  · let C := (chartAt ℂ s).symm '' closedBall (chartAt ℂ s s) r
    have hC : IsClosed C := ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ s).symm.continuousOn.mono hs)).isClosed
    have hn : φ p ∈ Cᶜ := by
      rintro ⟨z, hz, h⟩
      apply hsrc
      rw [← h]
      exact (chartAt ℂ s).map_target (hs hz)
    obtain ⟨ha, hd⟩ := affine_regular p (p.1 + 1)
    refine ⟨_, ha, hd, ?_⟩
    have hv := (continuous_fst.continuousAt (x := p)).eventually
      (Iio_mem_nhds (show p.1 < p.1 + 1 by linarith))
    filter_upwards [hc.eventually (hC.isOpen_compl.eventually_mem hn), hv] with q hq h
    exact iff_of_false (fun hh => hq (image_mono ball_subset_closedBall hh))
      (not_lt.mpr (sub_nonpos.mpr (le_of_lt h)))

end NonlinearBKNMorphism.Subexamples.MultiSection
