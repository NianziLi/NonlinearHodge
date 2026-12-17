import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Geometry.Mabuchi.StripKernel
import ComplexFiberBundle.Geometry.Mabuchi.KernelLevi

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
open NzLean.HolomorphicConnections.FiberSmoothing
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.BBMoll

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {μ : Measure (StripPoint n)} [μ.IsAddHaarMeasure]
  {A : Coord n → Bilinear n} {f : StripPoint n → ℝ}

/-- Time compression scales both real directions in the mixed inequality.
Only the spatial variation of the background form contributes an error. -/
theorem point_lower {h D : ℝ} {κ G : StripPoint n → ℝ} (hk : Kernel μ h D κ)
    (p : StripPoint n) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ y, κ y ≠ 0 → dist (A (p.2 - y.2)) (A p.2) ≤ ε/2)
    (he : ∀ w : StripPoint n,
      Integrable (fun y => κ y * fderiv ℝ (fderiv ℝ f) (dil h (center h p - y))
        ((1-4*h^2)*w.1,w.2) ((1-4*h^2)*w.1,w.2)) μ ∧
      fderiv ℝ (fderiv ℝ G) p w w =
        ∫ y, κ y * fderiv ℝ (fderiv ℝ f) (dil h (center h p - y))
          ((1-4*h^2)*w.1,w.2) ((1-4*h^2)*w.1,w.2) ∂μ)
    (hm : ∀ᵐ y ∂μ, κ y ≠ 0 → ∀ a b w,
      0 ≤ mixedValue A f (dil h (center h p - y)) a b w)
    (a b : ℝ) (w : Coord n) :
    -(ε * (a^2 + b^2 + ‖w‖^2)) ≤ mixedValue A G p a b w := by
  let v : StripPoint n := (a,w)
  let v' : StripPoint n := (b,Complex.I • w)
  let T := fun y : StripPoint n => dil h (center h p - y)
  let H := fun (q y : StripPoint n) =>
    fderiv ℝ (fderiv ℝ f) (T y) ((1-4*h^2)*q.1,q.2) ((1-4*h^2)*q.1,q.2)
  let c := -2 * (A p.2 w (Complex.I • w) + ε/2 * ‖w‖ ^ 2)
  have hleft := (hk.smooth.continuous.integrable_of_hasCompactSupport
    (μ := μ) hk.compact).mul_const c
  have hb : c ≤ fderiv ℝ (fderiv ℝ G) p v v + fderiv ℝ (fderiv ℝ G) p v' v' := by
    rw [(he v).2,(he v').2,← integral_add (he v).1 (he v').1]
    calc
      c = ∫ y, κ y * c ∂μ := by rw [integral_mul_const,hk.mass,one_mul]
      _ ≤ _ := by
        refine integral_mono_ae hleft ((he v).1.add (he v').1) ?_
        filter_upwards [hm] with y hy
        change κ y * c ≤ κ y * H v y + κ y * H v' y
        by_cases hz : κ y = 0
        · simp [hz]
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (hk.nonneg y)
        have h₁ := hy hz ((1-4*h^2)*a) ((1-4*h^2)*b) w
        change 0 ≤ 2 * A (p.2 - y.2) w (Complex.I • w) + H v y + H v' y at h₁
        have h₂ := LocalRoof.levi_variation (A := A) (ha y hz) w
        unfold c
        linarith only [h₁,h₂]
  unfold c v v' at hb
  unfold mixedValue
  linarith only [hb,mul_nonneg hε.le (sq_nonneg a),mul_nonneg hε.le (sq_nonneg b)]

/-- The mixed Levi lower bound holds uniformly on the closed time interval
and the smaller spatial ball as the convolution radii tend to zero. -/
theorem lower_F {h D : ℕ → ℝ} {κ G : ℕ → StripPoint n → ℝ}
    {x : Coord n} {r : ℝ} (hr : 0 < r) (hA : ContinuousOn A (ball x r))
    (hk : ∀ j, Kernel μ (h j) (D j) (κ j)) (hh : Tendsto h atTop (𝓝 0))
    (he : ∀ᶠ j in atTop, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x (r/2), ∀ w : StripPoint n,
      Integrable (fun y => κ j y * fderiv ℝ (fderiv ℝ f) (dil (h j) (center (h j) p - y))
        ((1-4*(h j)^2)*w.1,w.2) ((1-4*(h j)^2)*w.1,w.2)) μ ∧
      fderiv ℝ (fderiv ℝ (G j)) p w w =
        ∫ y, κ j y * fderiv ℝ (fderiv ℝ f) (dil (h j) (center (h j) p - y))
          ((1-4*(h j)^2)*w.1,w.2) ((1-4*(h j)^2)*w.1,w.2) ∂μ)
    (hm : ∀ᶠ j in atTop, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x (r/2),
      ∀ᵐ y ∂μ, κ j y ≠ 0 → ∀ a b w,
        0 ≤ mixedValue A f (dil (h j) (center (h j) p - y)) a b w) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x (r/2),
      ∀ (a b : ℝ) (w : Coord n), -(ε * (a^2 + b^2 + ‖w‖^2)) ≤ mixedValue A (G j) p a b w := by
  intro ε hε
  have hu : UniformContinuousOn A (closedBall x (3*r/4)) :=
    (isCompact_closedBall x (3*r/4)).uniformContinuousOn_of_continuous (f := A)
      (hA.mono (closedBall_subset_ball (by linarith)))
  obtain ⟨δ,hδ,hv⟩ := (Metric.uniformContinuousOn_iff (f := A)).mp hu (ε/2) (by positivity)
  filter_upwards [he,hm,hh.eventually (gt_mem_nhds (by positivity : 0 < r/4)),
    hh.eventually (gt_mem_nhds hδ)] with j hj hj' hjr hjδ
  intro p hp
  refine point_lower (hk j) p hε ?_ (hj p hp) (hj' p hp)
  intro y hy
  have ht : ‖y‖ < h j := by simpa using (hk j).support hy
  have h₁ : dist (p.2 - y.2) p.2 < h j := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (norm_snd_le y).trans_lt ht
  have h₂ := mem_ball.mp hp.2
  apply (hv _ _ _ _ (h₁.trans hjδ)).le
  · rw [mem_closedBall]
    linarith only [dist_triangle (p.2-y.2) p.2 x,h₁,h₂,hjr]
  · rw [mem_closedBall]
    linarith only [h₂,hr]

end ComplexFiberBundle.Geometry.Mabuchi.BBMoll
end
