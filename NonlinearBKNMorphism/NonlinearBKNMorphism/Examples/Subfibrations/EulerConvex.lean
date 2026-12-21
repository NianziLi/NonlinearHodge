import Mathlib

/-!
Small disks stay convex after a smooth change of coordinates. The estimate
uses local Lipschitz bounds for the derivative and for the inverse map.
-/

noncomputable section
open Set Metric Filter Topology
open scoped InnerProductSpace NNReal ContDiff

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

variable {f : ℂ → ℂ}

private theorem remainder {s : Set ℂ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) {C : ℝ≥0}
    (hC : LipschitzOnWith C (fderiv ℝ f) s) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hu := hs.inter (convex_closedBall x ‖y - x‖)
  have h₁ : x ∈ s ∩ closedBall x ‖y - x‖ := ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
  have h₂ : y ∈ s ∩ closedBall x ‖y - x‖ := ⟨hy, mem_closedBall.mpr (dist_eq_norm _ _).le⟩
  rw [sq, ← mul_assoc]
  refine hu.norm_image_sub_le_of_norm_fderiv_le' (s := s ∩ closedBall x ‖y - x‖) (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f x)
    (fun z hz => hd z hz.1) ?_ h₁ h₂
  intro z hz
  rw [← dist_eq_norm]
  exact (hC.dist_le_mul z hz.1 x hx).trans (mul_le_mul_of_nonneg_left
    (mem_closedBall.mp hz.2) C.coe_nonneg)

private theorem supports {s : Set ℂ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) {C : ℝ≥0}
    (hC : LipschitzOnWith C (fderiv ℝ f) s) {D : ℝ≥0}
    (hD : ∀ x ∈ s, ∀ y ∈ s, ‖y - x‖ ≤ D * ‖f y - f x‖)
    {c x y : ℂ} (hx : x ∈ s) (hy : y ∈ s)
    (hsmall : 2 * ‖f x - c‖ * C * (D : ℝ) ^ 2 ≤ 1) :
    ‖f x - c‖ ^ 2 + 2 * ⟪f x - c, fderiv ℝ f x (y - x)⟫_ℝ ≤ ‖f y - c‖ ^ 2 := by
  let e := f y - f x - fderiv ℝ f x (y - x)
  have h : ‖e‖ ≤ C * ((D : ℝ) * ‖f y - f x‖) ^ 2 :=
    (remainder hs hd hC hx hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hD x hx y hy) _) C.coe_nonneg)
  have he : -(‖f y - f x‖ ^ 2) ≤ 2 * ⟪f x - c, e⟫_ℝ := by
    have h₁ : 2 * ‖f x - c‖ * ‖e‖ ≤ ‖f y - f x‖ ^ 2 := by
      calc
        _ ≤ 2 * ‖f x - c‖ * (C * ((D : ℝ) * ‖f y - f x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = 2 * ‖f x - c‖ * C * (D : ℝ) ^ 2 * ‖f y - f x‖ ^ 2 := by ring
        _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hsmall
    linarith [(abs_le.mp (abs_real_inner_le_norm (f x - c) e)).1]
  have eq : ‖f y - c‖ ^ 2 =
      ‖f x - c‖ ^ 2 + 2 * ⟪f x - c, f y - f x⟫_ℝ + ‖f y - f x‖ ^ 2 := by
    rw [← norm_add_sq_real, show f x - c + (f y - f x) = f y - c by abel]
  unfold e at he
  rw [inner_sub_right] at he
  linarith

private theorem sublevel {s : Set ℂ} (hs : Convex ℝ s) {c : ℂ}
    (h : ∀ x ∈ s, ∀ y ∈ s,
      ‖f x - c‖ ^ 2 + 2 * ⟪f x - c, fderiv ℝ f x (y - x)⟫_ℝ ≤ ‖f y - c‖ ^ 2)
    {r : ℝ} (hr : 0 < r) : Convex ℝ (s ∩ f ⁻¹' ball c r) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  let z := a • x + b • y
  have hz := hs hx hy ha hb hab
  refine ⟨hz, ?_⟩
  have hin : a * ‖f x - c‖ ^ 2 + b * ‖f y - c‖ ^ 2 < r ^ 2 := by
    have hx₁ : ‖f x - c‖ ^ 2 < r ^ 2 := by
      exact pow_lt_pow_left₀ ((dist_eq_norm _ _).symm.trans_lt (mem_ball.mp hx')) (norm_nonneg _) (by decide)
    have hy₁ : ‖f y - c‖ ^ 2 < r ^ 2 := by
      exact pow_lt_pow_left₀ ((dist_eq_norm _ _).symm.trans_lt (mem_ball.mp hy')) (norm_nonneg _) (by decide)
    exact (convex_Iio (r ^ 2)) hx₁ hy₁ ha hb hab
  have he : a • (x - z) + b • (y - z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_self _
  have hi : a * ⟪f z - c, fderiv ℝ f z (x - z)⟫_ℝ +
      b * ⟪f z - c, fderiv ℝ f z (y - z)⟫_ℝ = 0 := by
    simpa only [map_add, map_smul, inner_add_right, real_inner_smul_right, map_zero, inner_zero_right]
      using congrArg (fun v => ⟪f z - c, fderiv ℝ f z v⟫_ℝ) he
  have hout : ‖f z - c‖ ^ 2 < r ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left (h z hz x hx) ha,
      mul_le_mul_of_nonneg_left (h z hz y hy) hb, hin, hi, congrArg (· * ‖f z - c‖ ^ 2) hab]
  change f z ∈ ball c r
  rw [mem_ball, dist_eq_norm]
  nlinarith

/-- For a local diffeomorphism, images of sufficiently small round disks
centered at its base point are convex. -/
theorem convex_disks (e : OpenPartialHomeomorph ℂ ℂ) {p : ℂ} (hp : p ∈ e.source)
    (he : ContDiffAt ℝ 1 e p) (hi : ContDiffAt ℝ 2 e.symm (e p)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Convex ℝ (e '' ball p r) := by
  obtain ⟨D, t, ht, hD⟩ := he.exists_lipschitzOnWith
  obtain ⟨C, u, hu, hC⟩ := (hi.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have he' : ContinuousAt (fun x => 2 * ‖e.symm x - p‖ * C * (D : ℝ) ^ 2) (e p) := by
    have := hi.continuousAt
    fun_prop
  have hsmall : ∀ᶠ x in 𝓝 (e p), 2 * ‖e.symm x - p‖ * C * (D : ℝ) ^ 2 < 1 :=
    he'.eventually (gt_mem_nhds (by simp [e.left_inv hp]))
  have hsub : ∀ᶠ x in 𝓝 (e p), e.symm x ∈ t :=
    hi.continuousAt.preimage_mem_nhds (by rwa [e.left_inv hp])
  have hadd : ∀ᶠ x in 𝓝 (e p), x ∈ e.target ∧ x ∈ u ∧ e.symm x ∈ t ∧
      DifferentiableAt ℝ e.symm x ∧ 2 * ‖e.symm x - p‖ * C * (D : ℝ) ^ 2 < 1 := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp), hu, hsub,
      hi.eventually (by simp), hsmall] with x hx hx' hxt hdx hsm
    exact ⟨hx,hx',hxt,hdx.differentiableAt (by norm_num),hsm⟩
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hadd
  have H : e.source ∩ e ⁻¹' ball (e p) δ ∈ 𝓝 p := inter_mem (e.open_source.mem_nhds hp)
    (he.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ))
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp H
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr hr'
  have heq : e '' ball p r = ball (e p) δ ∩ e.symm ⁻¹' ball p r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy₁,hy₂⟩ := hh (ball_subset_ball (le_of_lt hr') hy)
      exact ⟨hy₂, show e.symm (e y) ∈ ball p r by rwa [e.left_inv hy₁]⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨e.symm x, hx', e.right_inv (hs hx).1⟩
  have hL : ∀ x ∈ ball (e p) δ, ∀ y ∈ ball (e p) δ,
      ‖y - x‖ ≤ D * ‖e.symm y - e.symm x‖ := by
    intro x hx y hy
    have H' := hD.dist_le_mul (e.symm y) (hs hy).2.2.1 (e.symm x) (hs hx).2.2.1
    rwa [e.right_inv (hs hy).1, e.right_inv (hs hx).1, dist_eq_norm, dist_eq_norm] at H'
  rw [heq]
  exact sublevel (convex_ball _ _) (fun x hx y hy =>
    supports (convex_ball _ _) (fun _ hz => (hs hz).2.2.2.1)
      (hC.mono (fun _ hz => (hs hz).2.1)) hL hx hy (hs hx).2.2.2.2.le) hr

end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
