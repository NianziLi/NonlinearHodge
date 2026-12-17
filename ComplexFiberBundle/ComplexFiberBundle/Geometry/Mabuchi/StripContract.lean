import ComplexFiberBundle.Geometry.Mabuchi.RoofDensity

noncomputable section
open Set Filter
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {A : Bilinear n}


def stripProj (A : Bilinear n) (h w : Coord n) : ℂ :=
  ((A w (Complex.I • h) : ℂ) - Complex.I * A (Complex.I • w) (Complex.I • h)) /
    A h (Complex.I • h)

private theorem strip_smul (z : ℂ) (h : Coord n) :
    z • h = z.re • h + z.im • (Complex.I • h) := by
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Complex.real_smul,smul_eq_mul]
  rw [← mul_assoc,← add_mul,Complex.re_add_im]

private theorem strip_square (ha : RoofSemi A) (h w : Coord n) (z : ℂ) :
    A (w - z • h) (Complex.I • (w - z • h)) = A w (Complex.I • w) -
      2 * (z.re * A w (Complex.I • h) - z.im * A w h) +
      (z.re ^ 2 + z.im ^ 2) * A h (Complex.I • h) := by
  have he : Complex.I • (z • h) = z.re • (Complex.I • h) - z.im • h := by
    rw [strip_smul z h,smul_add,smul_comm Complex.I z.re,smul_comm Complex.I z.im,
      smul_smul,Complex.I_mul_I,neg_one_smul,smul_neg,sub_eq_add_neg]
  rw [smul_sub,he,strip_smul z h]
  simp only [map_sub,map_add,map_smul,sub_apply,add_apply,smul_apply,smul_eq_mul,
    ha.alt, ha.symm h w, ha.inv, ha.skew h w, ha.skew (Complex.I • h) h]
  ring

private theorem strip_real_bound (a b c t : ℝ) (ha : 0 ≤ a)
    (ht : t ∈ Icc (0:ℝ) 1) :
    -2 * (t * (b/a) * b - t * (-c/a) * c) +
      ((t * (b/a)) ^ 2 + (t * (-c/a)) ^ 2) * a ≤ 0 := by
  rcases ha.eq_or_lt with he|hp
  · simp [← he]
  have he : -2 * (t * (b/a) * b - t * (-c/a) * c) +
      ((t * (b/a)) ^ 2 + (t * (-c/a)) ^ 2) * a =
      -(t * (2-t) * (b^2 + c^2) / a) := by
    field_simp
    ring
  rw [he,neg_nonpos]
  exact div_nonneg (mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (by positivity)) ha

theorem strip_projection_contract (ha : RoofSemi A) (h w : Coord n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let u := w - ((t : ℂ) * stripProj A h w) • h
    A u (Complex.I • u) ≤ A w (Complex.I • w) := by
  dsimp only
  rw [strip_square ha]
  simp only [stripProj,ha.inv,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,one_mul,zero_mul,
    add_zero,zero_add,sub_zero,zero_sub]
  linarith only [strip_real_bound _ (A w (Complex.I • h)) (A w h) t (ha.nonneg h) ht]

private theorem strip_norm_bound {u w : Coord n} {M : ℝ} (hM : 1 ≤ M)
    (hl : ∀ x, M⁻¹ * ‖x‖ ^ 2 ≤ A x (Complex.I • x))
    (hu : ∀ x, A x (Complex.I • x) ≤ M * ‖x‖ ^ 2)
    (h : A u (Complex.I • u) ≤ A w (Complex.I • w)) : ‖u‖ ≤ M * ‖w‖ := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hs := (inv_mul_le_iff₀ hm).mp ((hl u).trans (h.trans (hu w)))
  exact le_of_sq_le_sq (by linarith only [hs]) (by positivity)

private theorem strip_error_bound (ha : RoofSemi A) {u w e : Coord n} {M d : ℝ}
    (hM : 1 ≤ M) (hu : ∀ x, A x (Complex.I • x) ≤ M * ‖x‖ ^ 2)
    (hA : ‖A‖ ≤ M) (he : ‖e‖ ≤ d)
    (h : A u (Complex.I • u) ≤ A w (Complex.I • w)) (hn : ‖u‖ ≤ M * ‖w‖) :
    A (u + e) (Complex.I • (u + e)) ≤ A w (Complex.I • w) +
      (4 * M^2) * (‖w‖ * d + d^2) := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hd := (norm_nonneg e).trans he
  have hcross : A u (Complex.I • e) ≤ M * (M * ‖w‖) * d := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    refine (A.le_opNorm₂ u (Complex.I • e)).trans ?_
    rw [norm_smul,Complex.norm_I,one_mul]
    gcongr
  have hee : A e (Complex.I • e) ≤ M ^ 2 * d ^ 2 := by
    refine (hu e).trans (mul_le_mul (by nlinarith : M ≤ M^2)
      (by gcongr) (sq_nonneg _) (sq_nonneg _))
  rw [smul_add,map_add A,add_apply,map_add (A u),map_add (A e),ha.symm e u]
  linarith only [h,hcross,hee,
    show 0 ≤ M^2 * ‖w‖ * d by positivity,show 0 ≤ M^2 * d^2 by positivity]

theorem strip_projection_error (ha : RoofSemi A) (h w : Coord n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (e : Coord n) {d M : ℝ}
    (hM : 1 ≤ M) (hl : ∀ x, M⁻¹ * ‖x‖ ^ 2 ≤ A x (Complex.I • x))
    (hu : ∀ x, A x (Complex.I • x) ≤ M * ‖x‖ ^ 2)
    (hA : ‖A‖ ≤ M) (he : ‖e‖ ≤ d) :
    let u := w - ((t : ℂ) * stripProj A h w) • h
    A (u + e) (Complex.I • (u + e)) ≤ A w (Complex.I • w) +
      (4 * M^2) * (‖w‖ * d + d^2) ∧ ‖u + e‖ ≤ M * ‖w‖ + d := by
  have h₁ := strip_projection_contract ha h w ht
  have h₂ := strip_norm_bound hM hl hu h₁
  exact ⟨strip_error_bound ha hM hu hA he h₁ h₂,
    (norm_add_le _ _).trans (add_le_add h₂ he)⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
