import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneSections
import NonlinearBKNMorphism.Geometry.Correspondence.SectionSampling

/-!
# Norm estimates in hyperplane charts

On a sufficiently small neighborhood, no nonzero section attaining
its maximum norm can vanish at the center. The neighborhood depends
only on the embedding and the center.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set Metric
open scoped Manifold Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates

universe u
variable {Y : ComplexManifold.{u}} {I : Type} [Fintype I] (c : Coordinates Y I)

def valueNorm (s : Y.carrier → ℂ) (y : Y.carrier) : ℝ := ‖s y‖ / ‖c.lift y‖

def frameNorm (U : V I →L[ℂ] ℂ) (y : Y.carrier) : ℝ :=
  ‖(U (c.lift y))⁻¹ • c.lift y‖

theorem frameNorm_pos {U : V I →L[ℂ] ℂ} {y : Y.carrier} (h : U (c.lift y) ≠ 0) :
    0 < c.frameNorm U y := norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero h) (c.nonzero y))

theorem valueNorm_mul (s : Y.carrier → ℂ) (U : V I →L[ℂ] ℂ) (y : Y.carrier) :
    c.valueNorm s y * c.frameNorm U y = ‖s y / U (c.lift y)‖ := by
  unfold valueNorm frameNorm
  rw [norm_smul,norm_inv,norm_div,div_eq_mul_inv,div_eq_mul_inv]
  have h := norm_ne_zero_iff.mpr (c.nonzero y)
  calc
    _ = ‖s y‖ * ‖U (c.lift y)‖⁻¹ * (‖c.lift y‖⁻¹ * ‖c.lift y‖) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h,mul_one]

theorem valueNorm_continuous {s : Y.carrier → ℂ} (hs : s ∈ c.sections) :
    Continuous (c.valueNorm s) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let U := innerSL ℂ (c.lift y)
  have hu : U (c.lift y) ≠ 0 := inner_self_ne_zero.mpr (c.nonzero y)
  have hv := (c.section_diff hs y U hu).continuousAt.norm
  have hw : ContinuousAt (c.frameNorm U) y := (c.normalized_diff y U hu).continuousAt.norm
  apply (hv.div hw (c.frameNorm_pos hu).ne').congr_of_eventuallyEq
  filter_upwards [(c.open_nonzero U).eventually_mem hu] with x hx
  change c.valueNorm s x = ‖s x / U (c.lift x)‖ / c.frameNorm U x
  rw [← c.valueNorm_mul,mul_div_cancel_right₀ _ (c.frameNorm_pos hx).ne']

theorem sampling_neighborhood (y : Y.carrier) :
    ∃ O : Set Y.carrier, IsOpen O ∧ y ∈ O ∧
      ∀ s ∈ c.sections, s y = 0 → ∀ x ∈ O, IsMaxOn (c.valueNorm s) univ x → s x = 0 := by
  let e := chartAt Y.model y
  have hy : y ∈ e.source := mem_chart_source _ _
  let U := innerSL ℂ (c.lift y)
  have hu : U (c.lift y) ≠ 0 := inner_self_ne_zero.mpr (c.nonzero y)
  let m := c.frameNorm U y
  have hm : 0 < m := c.frameNorm_pos hu
  have hc : ContinuousAt (c.frameNorm U) y := (c.normalized_diff y U hu).continuousAt.norm
  have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hy] using (e.symm.continuousAt (e.map_source hy)).tendsto
  have hh : ∀ᶠ t in 𝓝 (e y), t ∈ e.target ∧ U (c.lift (e.symm t)) ≠ 0 ∧
      m / 2 < c.frameNorm U (e.symm t) ∧ c.frameNorm U (e.symm t) < m * (3 / 2) := by
    have hn : ∀ᶠ x in 𝓝 y, U (c.lift x) ≠ 0 ∧ m / 2 < c.frameNorm U x ∧
        c.frameNorm U x < m * (3 / 2) :=
      ((c.open_nonzero U).eventually_mem hu).and
        ((hc.eventually (lt_mem_nhds (show m/2 < m by linarith))).and
          (hc.eventually (gt_mem_nhds (show m < m * (3/2) by linarith))))
    exact (e.open_target.eventually_mem (e.map_source hy)).and (ht.eventually hn)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨e.source ∩ e ⁻¹' ball (e y) (r/8),e.isOpen_inter_preimage isOpen_ball,
    ⟨hy,mem_ball_self (show 0 < r/8 by linarith)⟩,?_⟩
  rintro s hs h0 x ⟨hx,hx'⟩ hmax
  by_contra hne
  let M := c.valueNorm s x
  have hM : 0 < M := div_pos (norm_pos_iff.mpr hne) (norm_pos_iff.mpr (c.nonzero x))
  let f := (fun z => s z / U (c.lift z)) ∘ e.symm
  have hd : DifferentiableOn ℂ f (ball (e y) r) := by
    intro z hz
    obtain ⟨hz₁,hz₂,_⟩ := hb hz
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((c.section_diff hs _ U hz₂).comp z
        ((mdifferentiable_chart (I := 𝓘(ℂ,Y.model)) y).symm.mdifferentiableAt hz₁))).differentiableWithinAt
  have hbound (z) (hz : z ∈ ball (e y) r) : ‖f z‖ ≤ M * (m * (3/2)) := by
    rw [show f z = s (e.symm z) / U (c.lift (e.symm z)) from rfl,← c.valueNorm_mul]
    exact mul_le_mul (hmax (mem_univ _)) (hb hz).2.2.2.le (norm_nonneg _) hM.le
  have hf : f (e y) = 0 := by simp [f,e.left_inv hy,h0]
  have h := oscillation hr hd hbound hf hx'
  change ‖s (e.symm (e x)) / U (c.lift (e.symm (e x)))‖ ≤ _ at h
  rw [e.left_inv hx,← c.valueNorm_mul] at h
  have hl := (hb (show e x ∈ ball (e y) r from ball_subset_ball (show r/8 ≤ r by linarith) hx')).2.2.1
  rw [e.left_inv hx] at hl
  have := mul_lt_mul_of_pos_left hl hM
  change M * c.frameNorm U x ≤ _ at h
  linarith

end NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates
