import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Filter Metric Asymptotics
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem quadratic_estimate {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) {M : ℝ}
    (hb : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ M * ‖y - x‖^2 := by
  have hd (z : E) (hz : z ∈ s) : DifferentiableAt ℝ (fderiv ℝ f) z := by
    have h : ContDiffAt ℝ ∞ (fderiv ℝ f) z := (hf z hz).fderiv_right (by simp)
    exact h.differentiableAt (by simp)
  have hm : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (hb x hx)
  let T := s ∩ closedBall x ‖y - x‖
  have hT : Convex ℝ T := hs.inter (convex_closedBall _ _)
  have h₁ : x ∈ T := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have h₂ : y ∈ T := ⟨hy,mem_closedBall.mpr (by rw [dist_eq_norm])⟩
  have he (z : E) (hz : z ∈ T) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * ‖y - x‖ :=
    (hs.norm_image_sub_le_of_norm_fderiv_le hd hb hx hz.1).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz.2) hm)
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  exact hT.norm_image_sub_le_of_norm_fderiv_le'
    (fun z (hz : z ∈ T) => (hf z hz.1).differentiableAt (by simp)) he h₁ h₂

private theorem derivative_of_quadratic {x : E} {f : E → ℝ} {L : E →L[ℝ] ℝ} {C : ℝ}
    (h : ∀ᶠ y in 𝓝 x, |f y - f x - L (y - x)| ≤ C * ‖y - x‖^2) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  have hc : Continuous (fun y => C * ‖y - x‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have he : ∀ᶠ y in 𝓝 x, C * ‖y - x‖ < ε :=
    hc.continuousAt.eventually (eventually_lt_nhds (by simpa using hε))
  filter_upwards [h,he] with y hy hy'
  rw [Real.norm_eq_abs]
  apply hy.trans
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy'.le (norm_nonneg _)

variable {n : ℕ} {z : Coord n} {r : ℝ}

private theorem strip_estimate
    {A : Coord n → Bilinear n} {f : StripPoint n → ℝ} {F : ℕ → StripPoint n → ℝ}
    (hs : LocalApproximation A f (closedBall z (2*r)) F) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ closedBall z (2*r), ∀ y ∈ closedBall z (2*r),
      |f (t,y) - f (t,x) - stripD f (t,x) (0,y-x)| ≤ C * ‖y - x‖^2 := by
  obtain ⟨C,hC⟩ := hs.bound
  refine ⟨C,?_⟩
  intro t ht x hx y hy
  let s : Set (StripPoint n) := Icc (0:ℝ) 1 ×ˢ closedBall z (2*r)
  have hconv : Convex ℝ s := (convex_Icc _ _).prod (convex_closedBall z _)
  have ha : (t,x) ∈ s := ⟨ht,hx⟩
  have hb : (t,y) ∈ s := ⟨ht,hy⟩
  have he (j : ℕ) := quadratic_estimate hconv (hs.smooth j) (hC j) ha hb
  have hd : (t,y) - (t,x) = ((0:ℝ),y-x) := Prod.ext (sub_self _) rfl
  have hn : ‖((0:ℝ),y-x)‖ = ‖y-x‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  have h₁ := hs.value.tendsto_at ha
  have h₂ := hs.value.tendsto_at hb
  have hc : Continuous (fun L : StripPoint n →L[ℝ] ℝ => L ((0:ℝ),y - x)) :=
    continuous_id.clm_apply continuous_const
  have h₃ : Tendsto (fun i => fderiv ℝ (F i) (t,x) ((0:ℝ),y-x))
      atTop (𝓝 (stripD f (t,x) ((0:ℝ),y-x))) :=
    (hc.tendsto _).comp (hs.first.tendsto_at ha)
  refine le_of_tendsto (((h₂.sub h₁).sub h₃).abs) (Eventually.of_forall ?_)
  intro j
  simpa only [hd,hn] using he j

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
    {Ω : Forms n Y} {U : ℝ → Y → ℝ} {V : ℕ → ℝ → Y → ℝ} {ψ : Y → ℝ}

/-- Uniform spatial Taylor control, including the end times, for the
strip potential after adding a fixed smooth local term. -/
theorem uniform_taylor (hs : StripApproximation Ω U V) (hψ : SmoothPotential (n:=n) ψ)
    (c : Patch n Y) (hr : 0 < r) (hsub : closedBall z (2*r) ⊆ c.dom) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ closedBall z r,
      DifferentiableAt ℝ (fun w => localPath c U (t,w) + ψ (c.param w)) x ∧
      ∀ y ∈ closedBall z r,
        |localPath c U (t,y) + ψ (c.param y) - (localPath c U (t,x) + ψ (c.param x)) -
          fderiv ℝ (fun w => localPath c U (t,w) + ψ (c.param w)) x (y-x)| ≤ C * ‖y-x‖^2 := by
  let K := closedBall z (2*r)
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := strip_estimate (hs.compact c K hk hsub)
  let g := ψ ∘ c.param
  have hg (x : Coord n) (hx : x ∈ K) : ContDiffAt ℝ ∞ g x :=
    (hψ.2 c).contDiffAt (c.openDom.mem_nhds (hsub hx))
  have hd : ContinuousOn (fderiv ℝ (fderiv ℝ g)) K := by
    intro x hx
    have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ g) x := (hg x hx).fderiv_right (by simp)
    have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ g)) x := h₁.fderiv_right (by simp)
    exact h₂.continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ g)) hd
  have hi : closedBall z r ⊆ ball z (2*r) :=
    closedBall_subset_ball (by linarith)
  refine ⟨C + M,?_⟩
  intro t ht x hx
  have hx' : x ∈ K := ball_subset_closedBall (hi hx)
  let f := fun w => localPath c U (t,w) + ψ (c.param w)
  let L := (stripD (localPath c U) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ (Coord n)) +
    fderiv ℝ g x
  have hE (y : Coord n) (hy : y ∈ K) :
      |f y - f x - L (y-x)| ≤ (C + M) * ‖y-x‖^2 := by
    have h₁ := hC t ht x hx' y hy
    have h₂ := quadratic_estimate (convex_closedBall z (2*r)) hg hM hx' hy
    have h₃ : f y - f x - L (y-x) =
        (localPath c U (t,y) - localPath c U (t,x) - stripD (localPath c U) (t,x) (0,y-x)) +
        (g y - g x - fderiv ℝ g x (y-x)) := by
      change (localPath c U (t,y) + g y) - (localPath c U (t,x) + g x) -
        (stripD (localPath c U) (t,x) (0,y-x) + fderiv ℝ g x (y-x)) = _
      ring
    rw [h₃,add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hd' : HasFDerivAt f L x :=
    derivative_of_quadratic ((isOpen_ball.eventually_mem (hi hx)).mono
      fun y hy => hE y (ball_subset_closedBall hy))
  refine ⟨hd'.differentiableAt,fun y hy => ?_⟩
  change |f y - f x - fderiv ℝ f x (y-x)| ≤ _
  rw [hd'.fderiv]
  exact hE y (ball_subset_closedBall (hi hy))

end ComplexFiberBundle.Geometry.Mabuchi.BB
end