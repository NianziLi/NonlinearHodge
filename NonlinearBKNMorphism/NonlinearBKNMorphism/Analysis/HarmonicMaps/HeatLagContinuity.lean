import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenSecond

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma lag_kernel_hessian {s : ℝ} (hs : 0 < s) (x v w : E) :
    ContinuousAt (fun t => fderiv ℝ (fderiv ℝ (kernel t)) x v w) s := by
  have hk : ContinuousAt (fun t => kernel t x) s :=
    (kernel_smooth hs x).continuousAt.comp (f := fun t => (x,t))
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have hc : ContinuousAt (fun t : ℝ =>
      (inner ℝ x v * inner ℝ x w / (4*t^2) - inner ℝ v w / (2*t)) * kernel t x) s := by
    refine ContinuousAt.mul (ContinuousAt.sub ?_ ?_) hk
    · exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (show 4*s^2 ≠ 0 by positivity)
    · exact continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (show 2*s ≠ 0 by positivity)
  apply hc.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht using kernel_hessian ht x v w

private lemma lag_second_point (A : E → E ≃L[ℝ] E) {u : ℝ × E → F}
    (hu : Continuous u) (x y : E) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ =>
      fderiv ℝ (fderiv ℝ (fun z => frozen A p.1 z y • u (p.2,y))) x) (s,r) := by
  refine continuousAt_clm_apply.mpr fun v => ?_
  refine continuousAt_clm_apply.mpr fun w => ?_
  have hk := lag_kernel_hessian hs ((A y).symm (x-y)) ((A y).symm v) ((A y).symm w)
  have hc := (continuousAt_const (y := weight A y) |>.mul
    (hk.comp (f := fun p : ℝ × ℝ => p.1) (continuousAt_fst (p := (s,r)))))
  have hd : ContinuousAt (fun p : ℝ × ℝ => u (p.2,y)) (s,r) :=
    (hu.comp (continuous_snd.prodMk continuous_const)).continuousAt
  apply (hc.smul hd).congr_of_eventuallyEq
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,r), 0 < p.1 := (continuousAt_fst (p := (s,r))).tendsto (lt_mem_nhds hs)
  filter_upwards [he] with p hp
  rw [frozen_second_smul A hp]
  exact congrArg (fun b : ℝ => b • u (p.2,y)) (frozen_hessian A hp x y v w)

private lemma lag_time_point (A : E → E ≃L[ℝ] E) {u : ℝ × E → F}
    (hu : Continuous u) (x y : E) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (fun a => frozen A a x y • u (p.2,y)) p.1)
      (s,r) := by
  let e := stdOrthonormalBasis ℝ E
  have hc : ContinuousAt (fun t => deriv (fun a => frozen A a x y) t) s := by
    have hh : ContinuousAt (fun t =>
        ∑ i, fderiv ℝ (fderiv ℝ (kernel t)) ((A y).symm (x-y)) (e i) (e i)) s := by
      apply tendsto_finsetSum
      exact fun i _ => lag_kernel_hessian hs _ _ _
    apply ((continuousAt_const (y := weight A y)).mul hh).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with t ht using (frozen_time e A ht x y).deriv
  have hd : ContinuousAt (fun p : ℝ × ℝ => u (p.2,y)) (s,r) :=
    (hu.comp (continuous_snd.prodMk continuous_const)).continuousAt
  apply ((hc.comp (f := fun p : ℝ × ℝ => p.1) (continuousAt_fst (p := (s,r)))).smul hd).congr_of_eventuallyEq
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,r), 0 < p.1 := (continuousAt_fst (p := (s,r))).tendsto (lt_mem_nhds hs)
  filter_upwards [he] with p hp using frozen_time_smul A hp x y (u (p.2,y))

private lemma lag_hessian_le (A : E → E ≃L[ℝ] E) {s : ℝ} (hs : 0 < s) (x y : E) (v : F)
    {H M : ℝ} (h : ‖fderiv ℝ (fderiv ℝ (fun z => frozen A s z y)) x‖ ≤ H)
    (hv : ‖v‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fun z => frozen A s z y • v)) x‖ ≤ H * M := by
  let S := (ContinuousLinearMap.smulRightL ℝ E F).flip v
  have hS : ‖S‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hv)
    intro z
    change ‖z.smulRight v‖ ≤ M * ‖z‖
    rw [ContinuousLinearMap.norm_smulRight_apply,mul_comm M]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  rw [frozen_second_smul A hs,mul_comm H]
  exact (S.opNorm_comp_le _).trans (mul_le_mul hS h (norm_nonneg _) ((norm_nonneg _).trans hv))

variable [MeasurableSpace E] [BorelSpace E] (A : E → E ≃L[ℝ] E)
    {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap))
    {u : ℝ × E → F} (hu : Continuous u) {M : ℝ} (hM : ∀ p, ‖u p‖ ≤ M)
    (x : E) {s : ℝ} (hs : 0 < s) (r : ℝ)

include hL ha hi hac hu hM hs

/-- Joint continuity of the spatial Hessian in the positive kernel lag
and the independent source time. The source is only continuous and bounded. -/
theorem lag_second_continuous :
    ContinuousAt (fun p : ℝ × ℝ =>
      fderiv ℝ (fderiv ℝ (fun z => ∫ y, frozen A p.1 z y • u (p.2,y))) x) (s,r) := by
  obtain ⟨H,hH,h⟩ := frozen_interior_bound A hL ha hi hs x
  let J := fun (p : ℝ × ℝ) (y : E) =>
    fderiv ℝ (fderiv ℝ (fun z => frozen A p.1 z y • u (p.2,y))) x
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,r), 0 < p.1 := (continuousAt_fst (p := (s,r))).tendsto (lt_mem_nhds hs)
  have hc : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,r), p.1 ∈ Icc (s/2) (2*s) :=
    (continuousAt_fst (p := (s,r))).tendsto (Icc_mem_nhds (by linarith) (by linarith))
  have hg (z : ℝ) : Continuous (fun y => u (z,y)) := hu.comp (continuous_const.prodMk continuous_id)
  have hJ : ContinuousAt (fun p => ∫ y, J p y) (s,r) := by
    refine continuousAt_of_dominated (F := J) (bound := fun y => H y * M)
      ?_ ?_ (hH.mul_const M) (Eventually.of_forall fun y => lag_second_point A hu x y hs r)
    · filter_upwards [he] with p hp
      exact (frozen_second_continuous A hac hp (hg p.2) x).aestronglyMeasurable
    · filter_upwards [he,hc] with p hp ht
      exact Eventually.of_forall fun y => lag_hessian_le A hp x y _
        (h y x (Metric.mem_ball_self zero_lt_one) _ ht.1 ht.2).1 (hM _)
  apply hJ.congr_of_eventuallyEq
  filter_upwards [he] with p hp
  exact (frozen_spatial_second A hL ha hi hac hp (hg p.2) (fun y => hM _) x).fderiv

/-- Joint continuity of the partial derivative in the positive kernel lag,
with no time derivative taken on the source. -/
theorem lag_time_continuous :
    ContinuousAt (fun p : ℝ × ℝ =>
      deriv (fun a => ∫ y, frozen A a x y • u (p.2,y)) p.1) (s,r) := by
  obtain ⟨H,hH,h⟩ := frozen_interior_bound A hL ha hi hs x
  let J := fun (p : ℝ × ℝ) (y : E) => deriv (fun a => frozen A a x y • u (p.2,y)) p.1
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,r), 0 < p.1 := (continuousAt_fst (p := (s,r))).tendsto (lt_mem_nhds hs)
  have hc : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,r), p.1 ∈ Icc (s/2) (2*s) :=
    (continuousAt_fst (p := (s,r))).tendsto (Icc_mem_nhds (by linarith) (by linarith))
  have hg (z : ℝ) : Continuous (fun y => u (z,y)) := hu.comp (continuous_const.prodMk continuous_id)
  have hJ : ContinuousAt (fun p => ∫ y, J p y) (s,r) := by
    refine continuousAt_of_dominated (F := J) (bound := fun y => H y * M)
      ?_ ?_ (hH.mul_const M) (Eventually.of_forall fun y => lag_time_point A hu x y hs r)
    · filter_upwards [he] with p hp
      exact (frozen_time_continuous A hac hp (hg p.2) x).aestronglyMeasurable
    · filter_upwards [he,hc] with p hp ht
      apply Eventually.of_forall
      intro y
      have h' := (h y x (Metric.mem_ball_self zero_lt_one) _ ht.1 ht.2).2
      unfold J
      rw [frozen_time_smul A hp,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul h' (hM _) (norm_nonneg _) ((abs_nonneg _).trans h')
  apply hJ.congr_of_eventuallyEq
  filter_upwards [he] with p hp
  exact (frozen_spatial_time A hL ha hi hac hp (hg p.2) (fun y => hM _) x).deriv

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
