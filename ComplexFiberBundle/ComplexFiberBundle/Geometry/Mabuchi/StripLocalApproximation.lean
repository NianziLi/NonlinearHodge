import ComplexFiberBundle.Geometry.Mabuchi.StripUniform
import ComplexFiberBundle.Geometry.Mabuchi.StripKernelLower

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


variable {h s : ℝ} {κ : StripPoint n → ℝ} {g : StripPoint n → ℝ}

/-- Restrict a spacetime differential to the space variables. -/
def spatial (n : ℕ) : (StripPoint n →L[ℝ] ℝ) →L[ℝ] (Coord n →L[ℝ] ℝ) :=
  (compL ℝ (Coord n) (StripPoint n) ℝ).flip (inr ℝ ℝ (Coord n))

theorem spatial_norm (A : StripPoint n →L[ℝ] ℝ) : ‖spatial n A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖A (0,v)‖ ≤ _
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using A.le_opNorm (0,v)

/-- No time compression factor appears in the Hessian of a spatial slice. -/
theorem sliceH_F (hk : Kernel μ h D κ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (s : ℝ) (z : Coord n) :
    sliceH (F μ κ h g) (s,z) =
      (fderiv ℝ (S μ κ (spatial n ∘ (fderiv ℝ g ∘ dil h))) (center h (s,z))).comp
        (inr ℝ ℝ (Coord n)) := by
  let t := (center h (s,z)).1
  let G := fderiv ℝ g ∘ dil h
  have hG : Continuous G := (hg.continuous_fderiv (by simp)).comp
    (dil (E:=Coord n) h).continuous
  have he : fderiv ℝ (fun x => F μ κ h g (s,x)) =
      S μ κ (spatial n ∘ G) ∘ fun x => (t,x) := by
    rw [hk.S_comp hG]
    funext x
    have hF := (smooth_F hk hg.continuous).differentiable (by simp) (s,x)
    refine (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (F μ κ h g) (s,x) (0,v) = S μ κ G (t,x) (0,v)
    rw [fderiv_F hk hg hc hk.pos]
    simp only [G,t,center,mul_zero]
  change fderiv ℝ (fderiv ℝ (fun x => F μ κ h g (s,x))) z = _
  rw [he]
  exact (((hk.smooth_S ((spatial n).continuous.comp hG)).differentiable (by simp)
    (t,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)).fderiv

/-- Uniform first-order Taylor control on a smaller ball, applied below
to the derivative of a smooth end value. -/
theorem small_taylor {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : Coord n → V}
    (hr : 0 < r) (hv : ContDiffOn ℝ ∞ v (ball x r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ball x (r/2), ∀ h : ℝ, 0 < h → h ≤ r/8 → h < δ →
      ∀ y ∈ closedBall z h, ‖v y - v z - fderiv ℝ v z (y-z)‖ ≤ ε*h := by
  let K := closedBall x (3*r/4)
  have hs : K ⊆ ball x r := closedBall_subset_ball (by linarith)
  have hc : ContinuousOn (fderiv ℝ v) K := fun w hw =>
    (((hv.contDiffAt (isOpen_ball.mem_nhds (hs hw))).fderiv_right (m := 1)
      (by simp)).continuousAt).continuousWithinAt
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ,hδ,?_⟩
  intro z hz h hp hh hd y hy
  have hsub : closedBall z h ⊆ K := by
    intro w hw
    exact mem_closedBall.mpr ((dist_triangle w z x).trans
      (by linarith only [mem_closedBall.mp hw,mem_ball.mp hz,hh,hp]))
  have hz' := mem_closedBall_self (x:=z) hp.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show ‖y-z‖ ≤ h by rwa [← dist_eq_norm]) hε.le)
  refine (convex_closedBall z h).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) ?_ ?_ hz' hy
  · intro w hw
    exact (hv.contDiffAt (isOpen_ball.mem_nhds (hs (hsub hw)))).differentiableAt (by simp)
  intro w hw
  rw [← dist_eq_norm]
  exact (hU w (hsub hw) z (hsub hz') ((mem_closedBall.mp hw).trans_lt hd)).le

/-- Because only the time coordinate changes, the spatial gradient
differs from that at an end by at most three times L times h squared. -/
theorem end_gradient_error
    (hd : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x r, HasFDerivWithinAt f (stripD f p)
      (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p)
    (hl : LipschitzOnWith L (stripD f) (Icc (0:ℝ) 1 ×ˢ ball x r))
    (hp : 0 < h) (ht : s ∈ Icc (0:ℝ) 1) {z : Coord n} {y : StripPoint n}
    (hy : y ∈ closedBall (center h (s,z)) h)
    (he : dil h y ∈ Ioo (0:ℝ) 1 ×ˢ ball x r ∧ g =ᶠ[𝓝 (dil h y)] f) :
    ‖spatial n (fderiv ℝ g (dil h y)) - fderiv ℝ (fun w => f (s,w)) y.2‖ ≤ L * (3*h^2) := by
  have hm : (s,y.2) ∈ Icc (0:ℝ) 1 ×ˢ ball x r := ⟨ht,he.1.2⟩
  have hm' : dil h y ∈ Icc (0:ℝ) 1 ×ˢ ball x r := ⟨Ioo_subset_Icc_self he.1.1,he.1.2⟩
  rw [stripD_space ht (hd _ hm),he.2.fderiv_eq,← stripD_inside he.1.1]
  change ‖spatial n _ - spatial n (stripD f (s,y.2))‖ ≤ _
  rw [← map_sub]
  refine (spatial_norm _).trans ?_
  rw [← dist_eq_norm]
  refine (hl.dist_le_mul _ hm' _ hm).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  rw [Prod.dist_eq,Real.dist_eq]
  exact max_le (sample_close hp (p:=(s,z)) ht hy).1
    (show dist y.2 y.2 ≤ 3*h^2 by rw [dist_self]; positivity)

/-- Uniform convergence of the spatial Hessian on a smooth slice.
The kernel loses one spatial power of h in the affine estimate, while
the displacement in time is of order h squared. -/
theorem end_limit (hr : 0 < r)
    (hd : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x r, HasFDerivWithinAt f (stripD f p)
      (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p)
    (hl : LipschitzOnWith L (stripD f) (Icc (0:ℝ) 1 ×ˢ ball x r))
    (hD : 0 ≤ D) (hk : ∀ j, Kernel μ (ρ j) D (k j)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hs : ∀ j, ρ j ≤ r/8)
    (hu : ∀ j, ContDiff ℝ 1 (u j)) (hc : ∀ j, HasCompactSupport (u j))
    (he : ∀ j, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x (r/2), ∀ y ∈ closedBall (center (ρ j) p) (ρ j),
      dil (ρ j) y ∈ Ioo (0:ℝ) 1 ×ˢ ball x r ∧ u j =ᶠ[𝓝 (dil (ρ j) y)] f)
    (ht : s ∈ Icc (0:ℝ) 1) (hf : ContDiffOn ℝ ∞ (fun z => f (s,z)) (ball x r)) :
    TendstoUniformlyOn (fun j z => sliceH (F μ (k j) (ρ j) (u j)) (s,z))
      (fun z => sliceH f (s,z)) atTop (ball x (r/2)) := by
  let v := fderiv ℝ (fun z => f (s,z))
  have hv : ContDiffOn ℝ ∞ v (ball x r) := fun z hz =>
    ((hf.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right
      (m := ∞) (by simp)).contDiffWithinAt
  refine (Metric.tendstoUniformlyOn_iff (f := fun z => sliceH f (s,z))).mpr ?_
  intro ε hε
  let c := ε / (D+1)
  have hcp : 0 < c := by unfold c; positivity
  have hce : D*c < ε := calc
    D*c < (D+1)*c := mul_lt_mul_of_pos_right (lt_add_one _) hcp
    _ = ε := by unfold c; field_simp
  obtain ⟨δ,hδ,htay⟩ := small_taylor hr hv hcp
  have htend : Tendsto (fun j => D * (3*L*ρ j + c)) atTop (𝓝 (D*c)) := by
    simpa using (((hρ.const_mul (3*(L:ℝ))).add_const c).const_mul D)
  filter_upwards [hρ.eventually (gt_mem_nhds hδ),htend.eventually (gt_mem_nhds hce)]
    with j hj hj' z hz
  let G := spatial n ∘ (fderiv ℝ (u j) ∘ dil (ρ j))
  let B := (fderiv ℝ v z).comp (ContinuousLinearMap.snd ℝ ℝ (Coord n))
  let p := center (ρ j) (s,z)
  have hpos := (hk j).pos
  have hG : Continuous G := (spatial n).continuous.comp
    (((hu j).continuous_fderiv (by simp)).comp (dil (E:=Coord n) (ρ j)).continuous)
  have e : ‖fderiv ℝ (S μ (k j) G) p - B‖ ≤ D * (3*L*ρ j+c) := by
    apply kernel_affine_bound (hk j) hG B (v z) (by positivity)
    intro y hy
    have h1 : ‖G y - v y.2‖ ≤ L * (3*ρ j^2) :=
      end_gradient_error hd hl hpos ht hy (he j (s,z) ⟨ht,hz⟩ y hy)
    have h2 := htay z hz (ρ j) hpos (hs j) hj y.2
      (mem_closedBall.mpr (sample_close hpos (p:=(s,z)) ht hy).2)
    change ‖G y - v z - fderiv ℝ v z (y.2-z)‖ ≤ _
    rw [show G y - v z - fderiv ℝ v z (y.2-z) = G y - v y.2 +
      (v y.2 - v z - fderiv ℝ v z (y.2-z)) by abel]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by apply le_of_eq; ring))
  rw [dist_comm]
  refine (dist_eq_norm (sliceH (F μ (k j) (ρ j) (u j)) (s,z)) (sliceH f (s,z))).trans_lt ?_
  rw [sliceH_F (hk j) (hu j) (hc j)]
  refine lt_of_le_of_lt ?_ hj'
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖(fderiv ℝ (S μ (k j) G) p - B) (0,w)‖ ≤ _
  refine ((fderiv ℝ (S μ (k j) G) p - B).le_opNorm _).trans ?_
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right e (norm_nonneg _)


end ComplexFiberBundle.Geometry.Mabuchi.BBMoll
end


noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

open BBMoll

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Anisotropic local approximation up to the ends of a time strip.
The approximants are smooth on the entire coordinate space, and satisfy
the estimates on the closed time interval and half the original ball. -/
theorem strip_local_approximation {n : ℕ} (μ : Measure (StripPoint n)) [μ.IsAddHaarMeasure]
    {A : Coord n → Bilinear n} {f : StripPoint n → ℝ} {x : Coord n} {r : ℝ}
    (hr : 0 < r) (hA : ContinuousOn A (ball x r))
    (hd : DifferentiableOn ℝ f (Ioo (0:ℝ) 1 ×ˢ ball x r)) {L : ℝ≥0}
    (hl : LipschitzOnWith L (fderiv ℝ f) (Ioo (0:ℝ) 1 ×ˢ ball x r))
    (hc : ∀ z ∈ ball x r, ContinuousOn (fun t => f (t,z)) (Icc (0:ℝ) 1))
    (he : ∀ s, endTime s → ContDiffOn ℝ ∞ (fun z => f (s,z)) (ball x r))
    (hm : ∀ᵐ p ∂μ, p ∈ Ioo (0:ℝ) 1 ×ˢ ball x r →
      DifferentiableAt ℝ (fderiv ℝ f) p ∧ ∀ a b w, 0 ≤ mixedValue A f p a b w) :
    ∃ F, (∀ j, ContDiff ℝ ∞ (F j)) ∧ LocalApproximation A f (ball x (r/2)) F := by
  obtain ⟨D,ρ,k,hD,hk,hρ,hh,hs⟩ := kernel_sequence μ hr
  choose u hu hcu hloc using fun j => extension_on_block hr hd hl (hk j).pos (hh j) (hs j)
  have heq (j : ℕ) (p : StripPoint n) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ ball x (r/2))
      (y : StripPoint n) (hy : y ∈ closedBall (center (ρ j) p) (ρ j)) :
      dil (ρ j) y ∈ Ioo (0:ℝ) 1 ×ˢ ball x r ∧ u j =ᶠ[𝓝 (dil (ρ j) y)] f :=
    hloc j p hp y (closedBall_subset_closedBall (by linarith [(hk j).pos]) hy)
  obtain ⟨hder,hLip⟩ := stripD_boundary hd hl hc
  have hcont : ContinuousOn f (Icc (0:ℝ) 1 ×ˢ ball x r) := fun p hp =>
    (hder p hp).continuousWithinAt.mono (fun _ h => ⟨h.1,mem_univ _⟩)
  let G := fun j => F μ (k j) (ρ j) (u j)
  have hG (j : ℕ) : ContDiff ℝ ∞ (G j) := smooth_F (hk j) (hu j).continuous
  refine ⟨G,hG,fun j _ _ => (hG j).contDiffAt,?_,?_,⟨L,?_⟩,?_,?_,?_⟩
  · exact uniform_sample (G:=u) hr hcont hk hρ hh hs (fun j => (hu j).continuous)
      (fun j p hp y hy => (heq j p hp y hy).2.self_of_nhds)
  · exact uniform_first hr hLip.continuousOn hk hρ hh hs hu hcu heq
  · intro j p hp
    exact full_hessian_bound (hk j) (hu j) (hcu j) (by linarith [hh j]) p
      (isOpen_Ioo.prod isOpen_ball) hl (heq j p hp)
  · intro s h
    have ht : s ∈ Icc (0:ℝ) 1 := by rcases h with rfl|rfl <;> simp
    exact end_limit hr hder hLip hD hk hρ hs hu hcu heq ht (he s h)
  · intro p hp hp' a b
    have hm' : p ∈ Ioo (0:ℝ) 1 ×ˢ ball x r :=
      ⟨hp.1,ball_subset_ball (half_lt_self hr).le hp.2⟩
    have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
      ((isOpen_Ioo.prod isOpen_ball).eventually_mem hm').mono fun _ h =>
        hd.differentiableAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds h)
    exact space_hessian_limit hk hρ hu hcu p hdiff hp'
      (.of_forall fun j y hy => (heq j p ⟨Ioo_subset_Icc_self hp.1,hp.2⟩ y hy).2) a b
  · apply lower_F (f := f) (D := fun _ => D) hr hA hk hρ
    · refine .of_forall fun j p hp w => ?_
      exact second_F (hk j) (hu j) (hcu j) p hl
        (hm.mono fun _ h h' => (h h').1) (R := 3*ρ j/2) (by linarith [(hk j).pos])
        (hloc j p hp) w
    · refine .of_forall fun j p hp => ?_
      exact ae_sample (P := fun z => ∀ a b w, 0 ≤ mixedValue A f z a b w)
        (hk j) (hm.mono fun _ h h' => (h h').2) p (fun y hy => (heq j p hp y hy).1)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
