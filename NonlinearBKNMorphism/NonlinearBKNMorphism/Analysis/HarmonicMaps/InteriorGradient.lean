import NonlinearBKNMorphism.Analysis.HarmonicMaps.HessianComparison
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A local gradient estimate for variable-coefficient elliptic operators.
Reflecting the frame at one of the two points preserves the trace and makes
the negative radial curvature dominate the errors from varying coefficients. -/

set_option maxHeartbeats 2700000

noncomputable section

open Filter Set Metric
open scoped Topology

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι]

def secondTrace (V : ι → E) (f : E → F) (x : E) : F :=
  ∑ i, fderiv ℝ (fderiv ℝ f) x (V i) (V i)

structure FrameBounds (V : E → ι → E) (S : Set E) (K : ℝ) : Prop where
  bound : ∀ x ∈ S, ∀ i, ‖V x i‖ ≤ K
  lip : ∀ x ∈ S, ∀ y ∈ S, ∀ i, ‖V x i - V y i‖ ≤ K * ‖x - y‖
  expand : ∀ x ∈ S, ∀ d : E, ∃ v : ι → ℝ,
    (∑ i, v i • V x i) = d ∧ ∀ i, |v i| ≤ K * ‖d‖

theorem FrameBounds.mono {V : E → ι → E} {S T : Set E} {K : ℝ}
    (h : FrameBounds V S K) (hs : T ⊆ S) : FrameBounds V T K :=
  ⟨fun x hx => h.bound x (hs hx),
   fun x hx y hy => h.lip x (hs hx) y (hs hy),
   fun x hx => h.expand x (hs hx)⟩

private theorem reflection (H : E →L[ℝ] E →L[ℝ] ℝ) (A : ι → E)
    (v : ι → ℝ) (d : E) (t : ℝ) (hv : (∑ i, v i • A i) = d)
    (ht : 2 * t + t ^ 2 * (∑ i, v i ^ 2) = 0) :
    (∑ i, H (A i + (t * v i) • d) (A i + (t * v i) • d)) =
      ∑ i, H (A i) (A i) := by
  let L : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ d).comp H
  have h₁ : (∑ i, v i * H (A i) d) = H d d := by
    have h := congrArg L hv
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have h₂ : (∑ i, v i * H d (A i)) = H d d := by
    have h := congrArg (H d) hv
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have hi (i : ι) : H (A i + (t * v i) • d) (A i + (t * v i) • d) =
      H (A i) (A i) + t * (v i * H (A i) d) + t * (v i * H d (A i)) +
        t ^ 2 * (v i ^ 2 * H d d) := by
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h₁, h₂]
  linarith only [congrArg (fun r : ℝ => r * H d d) ht]

private theorem term_bound (A B d : E) (c k C K : ℝ)
    (hd : 0 < ‖d‖) (hk : 0 ≤ k) (hk' : k ≤ 1) (hC : 0 ≤ C)
    (hr : (C + 1) * ‖d‖ ≤ k) (hA : ‖A - B‖ ≤ K * ‖d‖) (hB : ‖B‖ ≤ K) :
    2 * (k / ‖d‖ * ‖A - B‖ ^ 2 - C * ‖A + c • d - B‖ ^ 2 + ‖B‖ ^ 2) ≤
      6 * K ^ 2 - C * (c ^ 2 * ‖d‖ ^ 2) := by
  have hr' : ‖d‖ ≤ 1 := by nlinarith [mul_nonneg hC hd.le]
  have ha := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have ht : c ^ 2 * ‖d‖ ^ 2 ≤ 2 * ‖A + c • d - B‖ ^ 2 + 2 * ‖A - B‖ ^ 2 := by
    have h₁ : ‖c • d‖ ≤ ‖A + c • d - B‖ + ‖A - B‖ := by
      calc
        _ = ‖(A + c • d - B) - (A - B)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h₂
    nlinarith only [h₂, sq_nonneg (‖A + c • d - B‖ - ‖A - B‖)]
  have hs : (k + C * ‖d‖) * ‖d‖ ≤ 2 := by
    calc
      _ ≤ 2 * ‖d‖ := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ ≤ 2 := by linarith
  have hc : (k / ‖d‖ + C) * ‖A - B‖ ^ 2 ≤ 2 * K ^ 2 := by
    calc
      _ ≤ (k / ‖d‖ + C) * (K * ‖d‖) ^ 2 :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ = (k + C * ‖d‖) * ‖d‖ * K ^ 2 := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  linarith only [hc, hb, mul_le_mul_of_nonneg_left ht hC]

private theorem no_positive_peak {V : E → ι → E} {S : Set E} {u : E → ℝ}
    {x y z : E} {K B C k : ℝ} (hV : FrameBounds V S K)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : ContDiffAt ℝ 2 u x) (hy' : ContDiffAt ℝ 2 u y)
    (hTx : |secondTrace (V x) u x| ≤ B) (hTy : |secondTrace (V y) u y| ≤ B)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hd : 0 < ‖x - y‖) (hr : (C + 1) * ‖x - y‖ ≤ k)
    (hbig : (6 * ((Fintype.card ι : ℝ) * K ^ 2) + 2 * B) *
      ((Fintype.card ι : ℝ) * K ^ 2) < 4 * C)
    (hp : ∀ a b : E, ∀ᶠ t in 𝓝 (0 : ℝ),
      score u z k C (x + t • a, y + t • b) ≤ score u z k C (x, y)) : False := by
  obtain ⟨v, hv, hv'⟩ := hV.expand x hx (x - y)
  let s := ∑ i, v i ^ 2
  have hs : 0 < s := by
    apply lt_of_not_ge
    intro h
    have hv0 (i : ι) : v i = 0 := by
      have hi : v i ^ 2 ≤ s := Finset.single_le_sum
        (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith only [hi, h]
    have hz : x - y = 0 := by rw [← hv]; simp [hv0]
    rw [hz, norm_zero] at hd
    exact lt_irrefl _ hd
  have hs' : s ≤ ((Fintype.card ι : ℝ) * K ^ 2) * ‖x - y‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, (K * ‖x - y‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv' i) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let t := -2 / s
  have ht : 2 * t + t ^ 2 * (∑ i, v i ^ 2) = 0 := by
    change 2 * (-2 / s) + (-2 / s) ^ 2 * s = 0
    field_simp <;> ring
  have ht' : (∑ i, (t * v i) ^ 2 * ‖x - y‖ ^ 2) = 4 / s * ‖x - y‖ ^ 2 := by
    simp only [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
    change (-2 / s) ^ 2 * s * ‖x - y‖ ^ 2 = _
    field_simp <;> ring
  have hi (i : ι) :
      fderiv ℝ (fderiv ℝ u) x (V x i + (t * v i) • (x - y))
        (V x i + (t * v i) • (x - y)) - fderiv ℝ (fderiv ℝ u) y (V y i) (V y i) ≤
      6 * K ^ 2 - C * ((t * v i) ^ 2 * ‖x - y‖ ^ 2) := by
    have h := hessian_comparison hx' hy' hd hk (t * v i)
      (hp (V x i + (t * v i) • (x - y)) (V y i))
    rw [show V x i + (t * v i) • (x - y) - V y i - (t * v i) • (x - y) =
      V x i - V y i by abel] at h
    exact h.trans (term_bound _ _ _ _ _ _ _ hd hk hk' hC hr
      (hV.lip x hx y hy i) (hV.bound y hy i))
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib,
    reflection (fderiv ℝ (fderiv ℝ u) x) (V x) v (x - y) t hv ht,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ht'] at total
  change secondTrace (V x) u x - secondTrace (V y) u y ≤ _ at total
  have hdiv : 4 * C * ‖x - y‖ ^ 2 / s ≤ 6 * ((Fintype.card ι : ℝ) * K ^ 2) + 2 * B := by
    rw [show 4 * C * ‖x - y‖ ^ 2 / s = C * (4 / s * ‖x - y‖ ^ 2) by ring]
    linarith only [total, (abs_le.mp hTx).1, (abs_le.mp hTy).2]
  have hm := (div_le_iff₀ hs).mp hdiv
  have hu := mul_le_mul_of_nonneg_left hs'
    (show 0 ≤ 6 * ((Fintype.card ι : ℝ) * K ^ 2) + 2 * B by positivity)
  have hn := mul_lt_mul_of_pos_right hbig (pow_pos hd 2)
  linarith only [hm, hu, hn]

/-- Uniform smallness and a bounded elliptic trace force small first derivatives
on an interior ball. The estimate is uniform over all the functions u. -/
theorem scalar_interior_gradient [ProperSpace E] {V : E → ι → E} {a : E}
    {R K B k : ℝ} (hR : 0 < R) (hV : FrameBounds V (closedBall a R) K)
    (hB : 0 ≤ B) (hk : 0 < k) (hk' : k ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : E → ℝ,
      (∀ x ∈ closedBall a R, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ closedBall a R, |secondTrace (V x) u x| ≤ B) →
      (∀ x ∈ closedBall a R, |u x| ≤ δ) →
      ∀ z ∈ closedBall a (R / 2), ∀ v : E, fderiv ℝ u z v ≤ k * ‖v‖ := by
  let P := (Fintype.card ι : ℝ) * K ^ 2
  let C := (6 * P + 2 * B) * P + 1
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hbig : (6 * P + 2 * B) * P < 4 * C := by
    dsimp only [C]
    linarith [show 0 ≤ (6 * P + 2 * B) * P by positivity]
  let ρ := min (R / 2) (k / (2 * (C + 1)))
  have hρ : 0 < ρ := lt_min (half_pos hR) (by positivity)
  have hρ₁ : ρ ≤ R / 2 := min_le_left _ _
  have hρ₂ : ρ * (2 * (C + 1)) ≤ k :=
    (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp (min_le_right _ _)
  refine ⟨ρ ^ 2 / 8, by positivity, ?_⟩
  intro u hu hT hsmall z hz v
  let D := closedBall z ρ
  have hzD : z ∈ D := mem_closedBall_self hρ.le
  have sub : D ⊆ closedBall a R := by
    intro x hx
    exact mem_closedBall.mpr (by
      linarith only [dist_triangle x z a, mem_closedBall.mp hx, mem_closedBall.mp hz, hρ₁])
  have hcont : ContinuousOn (score u z k C) (D ×ˢ D) := by
    intro p hp
    have h₁ : ContinuousAt (fun q : E × E => u q.1) p :=
      (hu _ (sub hp.1)).continuousAt.comp continuous_fst.continuousAt
    have h₂ : ContinuousAt (fun q : E × E => u q.2) p :=
      (hu _ (sub hp.2)).continuousAt.comp continuous_snd.continuousAt
    have hn : ContinuousAt (fun q : E × E => ‖q.1 - q.2‖) p :=
      (continuous_fst.sub continuous_snd).norm.continuousAt
    have hn' : ContinuousAt (fun q : E × E => ‖q.2 - z‖) p :=
      (continuous_snd.sub continuous_const).norm.continuousAt
    have h₃ : ContinuousAt (fun _ : E × E => k) p := continuousAt_const
    have h₄ : ContinuousAt (fun _ : E × E => C) p := continuousAt_const
    exact ((((h₁.sub h₂).sub (h₃.mul hn)).add (h₄.mul (hn.pow 2))).sub
      (hn'.pow 2)).continuousWithinAt
  have hc : IsCompact D := isCompact_closedBall _ _
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := (hc.prod hc).exists_isMaxOn
    (show (D ×ˢ D).Nonempty from ⟨(z, z), hzD, hzD⟩) hcont
  have htop : score u z k C (x, y) ≤ 0 := by
    apply le_of_not_gt
    intro hbad
    dsimp only [score] at hbad
    have hd₂ : ‖x - y‖ ≤ 2 * ρ := by
      have ht := dist_triangle x z y
      rw [dist_comm z y] at ht
      rw [← dist_eq_norm]
      linarith only [ht, mem_closedBall.mp hx, mem_closedBall.mp hy]
    have hr : (C + 1) * ‖x - y‖ ≤ k := by
      have h := mul_le_mul_of_nonneg_left hd₂ (by positivity : 0 ≤ C + 1)
      linarith only [h, hρ₂]
    have hsum : ‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 < ρ ^ 2 / 4 := by
      linarith only [hbad, (abs_le.mp (hsmall x (sub hx))).2,
        (abs_le.mp (hsmall y (sub hy))).1,
        mul_le_mul_of_nonneg_right hr (norm_nonneg (x - y))]
    have hnear : ‖x - y‖ + ‖y - z‖ < ρ := by
      apply lt_of_not_ge
      intro h
      have hh := pow_le_pow_left₀ hρ.le h 2
      nlinarith only [hh, hsum, sq_nonneg (‖x - y‖ - ‖y - z‖), sq_nonneg ρ]
    have hxi : x ∈ ball z ρ := by
      have ht := dist_triangle x y z
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht
      exact mem_ball.mpr (by rw [dist_eq_norm]; exact ht.trans_lt hnear)
    have hyi : y ∈ ball z ρ := by
      rw [mem_ball, dist_eq_norm]
      exact (le_add_of_nonneg_left (norm_nonneg (x - y))).trans_lt hnear
    have hd : 0 < ‖x - y‖ := by
      apply lt_of_not_ge
      intro h
      have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
      rw [he] at hbad
      simp only [sub_self, norm_zero] at hbad
      linarith only [hbad, sq_nonneg ‖y - z‖]
    have hp (a' b' : E) : ∀ᶠ t in 𝓝 (0 : ℝ),
        score u z k C (x + t • a', y + t • b') ≤ score u z k C (x, y) := by
      have h₁ : ∀ᶠ w in 𝓝 x, w ∈ ball z ρ := isOpen_ball.mem_nhds hxi
      have h₂ : ∀ᶠ w in 𝓝 y, w ∈ ball z ρ := isOpen_ball.mem_nhds hyi
      filter_upwards [(line_tendsto x a').eventually h₁,
        (line_tendsto y b').eventually h₂] with t ht ht'
      exact hm (show (x + t • a', y + t • b') ∈ D ×ˢ D from
        ⟨ball_subset_closedBall ht, ball_subset_closedBall ht'⟩)
    exact no_positive_peak hV (sub hx) (sub hy) (hu _ (sub hx)) (hu _ (sub hy))
      (hT _ (sub hx)) (hT _ (sub hy)) hB hC.le hk.le hk' hd hr hbig hp
  apply directional_le ((hu z (sub hzD)).differentiableAt (by norm_num))
  filter_upwards [ball_mem_nhds z hρ] with w hw
  have h := (hm (show (w, z) ∈ D ×ˢ D from ⟨ball_subset_closedBall hw, hzD⟩)).trans htop
  dsimp only [score] at h
  rw [sub_self, norm_zero] at h
  linarith only [h, mul_nonneg hC.le (sq_nonneg ‖w - z‖)]

end ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

end
