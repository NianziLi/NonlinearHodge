import NonlinearBKNMorphism.Geometry.HodgeVariation.HausdorffSmoothMarkedClasses

open Metric Set
noncomputable section

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation

variable {S : Type*} [MetricSpace S] {f : ℂ → S} {x u v : ℂ} {r δ R : ℝ}

/-- Among pairs witnessing a fixed oscillation, choose a pair whose
separation relative to its distance from the boundary is within a factor
of two of optimal. Compactness gives a positive absolute separation. -/
private theorem select_disk_pair (hr : 0 < r) (hδ : 0 < δ)
    (hf : ContinuousOn f (closedBall x r)) (hu : u ∈ ball x r) (hv : v ∈ ball x r)
    (hd : δ ≤ dist (f u) (f v)) :
    ∃ a ∈ ball x r, ∃ b ∈ ball x r, 0 < dist a b ∧ δ ≤ dist (f a) (f b) ∧
      ∀ p ∈ ball x r, ∀ q ∈ ball x r, δ ≤ dist (f p) (f q) →
        dist a b / (r - dist a x) < 2 * (dist p q / (r - dist p x)) := by
  let D : Set ℝ := {s | ∃ p ∈ ball x r, ∃ q ∈ ball x r,
    δ ≤ dist (f p) (f q) ∧ s = dist p q / (r - dist p x)}
  have hD : D.Nonempty := ⟨_, u, hu, v, hv, hd, rfl⟩
  obtain ⟨ε, hε, hsep⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall x r).uniformContinuousOn_of_continuous hf) δ hδ
  have sep (p q : ℂ) (hp : p ∈ ball x r) (hq : q ∈ ball x r)
      (h : δ ≤ dist (f p) (f q)) : ε ≤ dist p q :=
    le_of_not_gt fun e => h.not_gt
      (hsep p (ball_subset_closedBall hp) q (ball_subset_closedBall hq) e)
  have hlow : ∀ s ∈ D, ε / r ≤ s := by
    rintro _ ⟨p, hp, q, hq, hpq, rfl⟩
    exact div_le_div₀ dist_nonneg (sep p q hp hq hpq) (sub_pos.mpr (mem_ball.mp hp))
      (sub_le_self r dist_nonneg)
  have hpos : 0 < sInf D := (div_pos hε hr).trans_le (le_csInf hD hlow)
  obtain ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, hratio⟩ :=
    exists_lt_of_csInf_lt hD (show sInf D < 2 * sInf D by linarith)
  refine ⟨a, ha, b, hb, hε.trans_le (sep a b ha hb hab), hab, ?_⟩
  intro p hp q hq hpq
  have hin : dist p q / (r - dist p x) ∈ D := ⟨p, hp, q, hq, hpq, rfl⟩
  exact hratio.trans_le (mul_le_mul_of_nonneg_left (csInf_le ⟨_, hlow⟩ hin) (by norm_num))

/-- Rescale a disk so that the image oscillates by at least δ on the unit
disk, but by at most δ on the quarter-disk about every point of the
closed disk of radius R. No differentiability or compactness of the
target is needed. -/
theorem rescale_disk (hr : 0 < r) (hδ : 0 < δ) (hR : 2 ≤ R)
    (hf : ContinuousOn f (closedBall x r))
    (hu : u ∈ closedBall x (r/2)) (hv : v ∈ closedBall x (r/2))
    (hd : δ ≤ dist (f u) (f v)) (hsmall : dist u v ≤ r/(16*R)) :
    ∃ (a : ℂ) (l : ℝ), 0 < l ∧
      (∃ t ∈ closedBall (0 : ℂ) 1, δ ≤ dist (f a) (f (a + l • t))) ∧
      ∀ z ∈ closedBall (0 : ℂ) R, a + l • z ∈ ball x r ∧
        ∀ w ∈ ball z (1/4), dist (f (a + l • w)) (f (a + l • z)) ≤ δ := by
  have hR' : 0 < R := by linarith
  have hu' := closedBall_subset_ball (half_lt_self hr) hu
  have hv' := closedBall_subset_ball (half_lt_self hr) hv
  obtain ⟨a, ha, b, _, hl, hab, opt⟩ := select_disk_pair hr hδ hf hu' hv' hd
  let l := dist a b
  let m := r - dist a x
  have hm : 0 < m := sub_pos.mpr (mem_ball.mp ha)
  change 0 < l at hl
  have hbound : dist u v / (r - dist u x) ≤ 1 / (8 * R) := by
    calc
      _ ≤ (r / (16 * R)) / (r/2) := div_le_div₀ (by positivity) hsmall
        (half_pos hr) (by linarith [mem_closedBall.mp hu])
      _ = _ := by field_simp; ring
  have hscale : l * R < m / 4 := by
    have h : l / m < 1 / (4 * R) := calc
      _ < 2 * (dist u v / (r - dist u x)) := opt u hu' v hv' hd
      _ ≤ 2 * (1 / (8 * R)) := by gcongr
      _ = _ := by field_simp; ring
    rw [div_lt_div_iff₀ hm (by positivity)] at h
    linarith
  refine ⟨a, l, hl, ⟨l⁻¹ • (b - a), ?_, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le),
      ← dist_eq_norm, dist_comm b a]
    exact (inv_mul_cancel₀ hl.ne').le
  · rw [smul_inv_smul₀ hl.ne', add_sub_cancel]
    exact hab
  let P : ℂ → ℂ := fun z => a + l • z
  have sim (w z : ℂ) : dist (P w) (P z) = l * dist w z := by
    unfold P
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hl.le]
  have margin (z : ℂ) (hz : dist z 0 ≤ 2 * R) : m/2 < r - dist (P z) x := by
    have h := sim z 0
    rw [show P 0 = a by simp [P]] at h
    have hm' : m = r - dist a x := rfl
    linarith [dist_triangle (P z) a x, mul_le_mul_of_nonneg_left hz hl.le]
  have inside (z : ℂ) (hz : dist z 0 ≤ 2 * R) : P z ∈ ball x r :=
    mem_ball.mpr (sub_pos.mp ((half_pos hm).trans (margin z hz)))
  intro z hz
  have hz' := mem_closedBall.mp hz
  refine ⟨inside z (by linarith), ?_⟩
  intro w hw
  have hw' := mem_ball.mp hw
  have hwR : dist w 0 ≤ 2 * R := by linarith [dist_triangle w z 0]
  have hmw := margin w hwR
  have hnear : dist (P w) (P z) < l / 4 := by
    rw [sim]
    linarith [mul_lt_mul_of_pos_left hw' hl]
  by_contra! hbad
  have h : l / m < 2 * (dist (P w) (P z) / (r - dist (P w) x)) :=
    opt (P w) (inside w hwR) (P z) (inside z (by linarith)) hbad.le
  rw [← mul_div_assoc, div_lt_div_iff₀ hm ((half_pos hm).trans hmw)] at h
  linarith only [h, mul_lt_mul_of_pos_left hmw hl, mul_lt_mul_of_pos_right hnear hm]

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
