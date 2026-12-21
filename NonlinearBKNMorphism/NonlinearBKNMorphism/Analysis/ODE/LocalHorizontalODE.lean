import Mathlib.Analysis.ODE.PicardLindelof
import NonlinearBKNMorphism.Geometry.ParallelTransport.CompactFiberCompleteness

/-! # Uniform local existence for the time-dependent horizontal equation -/

noncomputable section
open Set Metric Filter Topology
open scoped Manifold NNReal
open ODE

namespace NonlinearHodge.PaperGeometry.ProperHorizontalLift

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The fixed point of Picard iteration stays in the ball used to construct
it. This retains the chart-domain estimate while solving the equation. -/
private theorem solution_in_ball {v : ℝ → F → F} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ : F} {R C L : ℝ≥0} (a : IsPicardLindelof v t₀ x₀ R 0 C L) :
    ∃ f : ℝ → F, f t₀ = x₀ ∧ ∀ t ∈ Icc tmin tmax,
      HasDerivWithinAt f (v t (f t)) (Icc tmin tmax) t ∧
      f t ∈ closedBall x₀ R := by
  obtain ⟨f, hf⟩ := FunSpace.exists_isFixedPt_next a (mem_closedBall_self le_rfl)
  refine ⟨f.compProj, by rw [FunSpace.compProj_val, ← hf, FunSpace.next_apply₀],
    fun t ht => ⟨?_, f.compProj_mem_closedBall a.mul_max_le⟩⟩
  apply (hasDerivWithinAt_picard_Icc t₀.2 a.continuousOn_uncurry
    f.continuous_compProj.continuousOn (fun _ _ => f.compProj_mem_closedBall a.mul_max_le)
    x₀ ht).congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hf]
  rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

/-- A C¹ time-dependent coordinate vector field supplies a common
positive existence time for all nearby initial conditions. The complete
solution segment stays in any prescribed chart neighborhood. -/
theorem coordinate_uniform_existence (A : ℝ × F → F) (p : ℝ × F)
    (smooth : ContDiffAt ℝ 1 A p) {W : Set (ℝ × F)} (hW : W ∈ 𝓝 p) :
    ∃ N ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ N, ∃ f : ℝ → F, f r.1 = r.2 ∧
      ∀ t ∈ Icc r.1 (r.1 + ε), HasDerivWithinAt f (A (t,f t)) (Icc r.1 (r.1 + ε)) t ∧
        (t,f t) ∈ W := by
  obtain ⟨L,D,hD,hLip⟩ := smooth.exists_lipschitzOnWith
  let C := 1 + ‖A p‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : {q | ‖A q‖ < C} ∈ 𝓝 p :=
    smooth.continuousAt.norm (Iio_mem_nhds (by dsimp [C]; linarith : ‖A p‖ < C))
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hW hD) hb)
  let δ := R / 3
  let ε := min δ (δ/C)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he : 0 < ε := lt_min hd (div_pos hd hC)
  have de : ε ≤ δ := min_le_left .. 
  refine ⟨ball p δ, ball_mem_nhds _ hd, ε, he, ?_⟩
  intro r hr
  have box {t : ℝ} (ht : t ∈ Icc r.1 (r.1 + ε)) {z : F} (hz : z ∈ closedBall r.2 δ) :
      (t,z) ∈ W ∩ D ∩ {q | ‖A q‖ < C} := by
    apply hball
    apply lt_of_le_of_lt (dist_triangle _ r _)
    have htr : dist (t,z) r ≤ δ := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact ⟨by linarith [ht.2], hz⟩
    change dist r p < δ at hr
    change dist (t,z) r + dist r p < R
    dsimp [δ] at *
    linarith
  let t₀ : Icc r.1 (r.1 + ε) := ⟨r.1, le_rfl, le_add_of_nonneg_right he.le⟩
  have pl : IsPicardLindelof (fun t z => A (t,z)) t₀ r.2 ⟨δ,hd.le⟩ 0 ⟨C,hC.le⟩ L := {
    lipschitzOnWith := by
      intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa [Prod.dist_eq, max_eq_right dist_nonneg] using hLip.dist_le_mul _ (box ht hx).1.2 _ (box ht hy).1.2
    continuousOn := by
      intro x hx
      apply hLip.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      intro t ht
      exact (box ht hx).1.2
    norm_le := fun t ht x hx => (box ht hx).2.le
    mul_max_le := by
      change C * max (r.1 + ε - r.1) (r.1 - r.1) ≤ δ - (0 : ℝ)
      rw [sub_zero]
      simp only [add_sub_cancel_left,sub_self,max_eq_left he.le]
      have := (le_div_iff₀ hC).mp (min_le_right δ (δ/C))
      simpa [mul_comm, ε] using this }
  obtain ⟨f, hinit, hsol⟩ := solution_in_ball pl
  exact ⟨f, hinit, fun t ht => ⟨(hsol t ht).1, (box ht (hsol t ht).2).1.1⟩⟩

end NonlinearHodge.PaperGeometry.ProperHorizontalLift
