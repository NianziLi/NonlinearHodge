import ComplexFiberBundle.Geometry.Mabuchi.StripIntegral
import ComplexFiberBundle.Geometry.Mabuchi.StripHessianBounds
import ComplexFiberBundle.Geometry.Mabuchi.StripBoundaryDerivative

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.BBMoll
open WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {μ : Measure (StripPoint n)} [μ.IsAddHaarMeasure]
    {ρ : ℕ → ℝ} {D r : ℝ} {k : ℕ → StripPoint n → ℝ}
    {f : StripPoint n → ℝ} {u : ℕ → StripPoint n → ℝ} {x : Coord n}
    {L : ℝ≥0}


theorem stripD_inside {p : StripPoint n} (hp : p.1 ∈ Ioo (0:ℝ) 1) :
    stripD f p = fderiv ℝ f p := by
  exact fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hp.1 hp.2) univ_mem)

theorem uniform_sample {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {g : StripPoint n → V} {G : ℕ → StripPoint n → V}
    (hr : 0 < r) (hg : ContinuousOn g (Icc (0:ℝ) 1 ×ˢ ball x r))
    (hk : ∀ j, Kernel μ (ρ j) D (k j)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hh : ∀ j, ρ j ≤ 1/4) (hs : ∀ j, ρ j ≤ r/8)
    (hG : ∀ j, Continuous (G j))
    (he : ∀ j, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x (r/2), ∀ y ∈ closedBall (center (ρ j) p) (ρ j),
      G j (dil (ρ j) y) = g (dil (ρ j) y)) :
    TendstoUniformlyOn (fun j p => S μ (k j) (G j ∘ dil (ρ j)) (center (ρ j) p)) g atTop
      (Icc (0:ℝ) 1 ×ˢ ball x (r/2)) := by
  let K := Icc (0:ℝ) 1 ×ˢ closedBall x (3*r/4)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn g K := hg.mono (fun _ hp =>
    ⟨hp.1,closedBall_subset_ball (by linarith : 3*r/4 < r) hp.2⟩)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc) (ε/2) (half_pos hε)
  filter_upwards [hρ.eventually (gt_mem_nhds hδ)] with j hj p hp
  have hpos := (hk j).pos
  have hpK : p ∈ K := ⟨hp.1,closedBall_subset_closedBall (by linarith : r/2 ≤ 3*r/4)
    (ball_subset_closedBall hp.2)⟩
  rw [dist_comm]
  refine lt_of_le_of_lt (dist_convolution_le (half_pos hε).le (hk j).support
    (hk j).nonneg (hk j).mass ((hG j).comp (dil (E:=Coord n) (ρ j)).continuous).aestronglyMeasurable ?_)
    (half_lt_self hε)
  intro y hy
  have hy' := ball_subset_closedBall hy
  have hb := sample_mem hpos (hh j) (hs j) hp
    (closedBall_subset_closedBall (by linarith : ρ j ≤ 3*ρ j/2) hy')
  have hyK : dil (ρ j) y ∈ K := ⟨Ioo_subset_Icc_self (block_subset hpos hr hb).1,hb.2⟩
  rw [Function.comp_apply,he j p hp y hy']
  exact (hd _ hyK _ hpK ((sample_dist hpos (hh j) hp.1 hy').trans_lt hj)).le

theorem compress_error (h : ℝ) (v : StripPoint n) :
    ‖dil (1-4*h^2) v - v‖ ≤ 4*h^2 * ‖v‖ := by
  have he : dil (1-4*h^2) v - v = ((-(4*h^2))*v.1,(0:Coord n)) := by
    ext
    · simp only [Prod.fst_sub,dil_apply]
      ring
    · simp [dil_apply]
  rw [he,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_mul,norm_neg,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 4*h^2),Prod.norm_def]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

theorem uniform_first
    (hr : 0 < r) (hf : ContinuousOn (stripD f) (Icc (0:ℝ) 1 ×ˢ ball x r))
    (hk : ∀ j, Kernel μ (ρ j) D (k j)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hh : ∀ j, ρ j ≤ 1/4) (hs : ∀ j, ρ j ≤ r/8)
    (hu : ∀ j, ContDiff ℝ 1 (u j)) (hc : ∀ j, HasCompactSupport (u j))
    (he : ∀ j, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x (r/2), ∀ y ∈ closedBall (center (ρ j) p) (ρ j),
      dil (ρ j) y ∈ Ioo (0:ℝ) 1 ×ˢ ball x r ∧ u j =ᶠ[𝓝 (dil (ρ j) y)] f) :
    TendstoUniformlyOn (fun j => fderiv ℝ (F μ (k j) (ρ j) (u j))) (stripD f) atTop
      (Icc (0:ℝ) 1 ×ˢ ball x (r/2)) := by
  have hg := uniform_sample (G := fun j => fderiv ℝ (u j)) hr hf hk hρ hh hs
    (fun j => (hu j).continuous_fderiv (by simp)) (fun j p hp y hy =>
      (he j p hp y hy).2.fderiv_eq.trans (stripD_inside (he j p hp y hy).1.1).symm)
  have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ closedBall x (r/2)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (hf.mono fun _ hp => ⟨hp.1,closedBall_subset_ball (half_lt_self hr) hp.2⟩)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hv : Tendsto (fun j => M * (4*ρ j^2)) atTop (𝓝 0) := by
    simpa using ((hρ.pow 2).const_mul 4).const_mul M
  filter_upwards [hv.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendstoUniformlyOn_iff.mp hg (ε/2) (half_pos hε)] with j hj hgj p hp
  let A := S μ (k j) (fderiv ℝ (u j) ∘ dil (ρ j)) (center (ρ j) p)
  let B := stripD f p
  have hB : ‖B‖ ≤ M := hM p ⟨hp.1,ball_subset_closedBall hp.2⟩
  have hA : ‖A-B‖ < ε/2 := by rw [← dist_eq_norm,dist_comm]; exact hgj p hp
  have hpos := (hk j).pos
  have hsmall := hh j
  have hc' : |1-4*ρ j^2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt ?_ (show ‖A-B‖ + ‖B‖ * (4*ρ j^2) < ε by
    linarith [mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 4*ρ j^2)])
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply,fderiv_F (hk j) (hu j) (hc j) hpos]
  let w := dil (1-4*ρ j^2) v
  change ‖A w - B v‖ ≤ _
  rw [show A w - B v = (A-B) w + B (w-v) by rw [sub_apply,map_sub]; abel,add_mul,mul_assoc ‖B‖]
  exact (norm_add_le _ _).trans (add_le_add
    (((A-B).le_opNorm _).trans (mul_le_mul_of_nonneg_left (dil_norm_le hc' v) (norm_nonneg _)))
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (compress_error (ρ j) v) (norm_nonneg _))))


end ComplexFiberBundle.Geometry.Mabuchi.BBMoll
end
