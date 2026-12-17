import ComplexFiberBundle.Geometry.Mabuchi.RoofAlex
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKRealCoordinates

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff NNReal Asymptotics
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open Complex (I)

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ} {φ : Coord n → ℝ} {x : Coord n}

/-- The holomorphic linear Taylor term at scale 1/N, after multiplication
of the potential by N². -/
def linearPhase (φ : Coord n → ℝ) (x : Coord n) (N : ℕ) :
    Coord n →L[ℂ] ℂ :=
  (N : ℂ) • StrongDual.extendRCLike (fderiv ℝ φ x)

theorem linearPhase_re (φ : Coord n → ℝ) (x : Coord n) (N : ℕ) (w : Coord n) :
    (linearPhase φ x N w).re = (N : ℝ) * fderiv ℝ φ x w := by
  change ((N : ℂ) * ((fderiv ℝ φ x w : ℂ) - I * (fderiv ℝ φ x (I • w) : ℂ))).re = _
  simp [Complex.mul_re]

theorem linearPhase_norm (φ : Coord n → ℝ) (x : Coord n) (N : ℕ) (w : Coord n) :
    ‖linearPhase φ x N w‖ ≤ ‖fderiv ℝ φ x‖ * ((N:ℝ) * ‖w‖) := by
  apply le_trans ((linearPhase φ x N).le_opNorm w)
  rw [linearPhase,norm_smul,Complex.norm_natCast,StrongDual.norm_extendRCLike]
  exact le_of_eq (by ring)

private theorem split_scalar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (a : ℂ) (x : E) :
    a • x = a.re • x + a.im • (I • x) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul,← add_smul]
  exact congrArg (· • x) (Complex.re_add_im a).symm

/-- The part of a real Hessian that contributes the real part of a
holomorphic quadratic polynomial. No symmetry of the form is used. -/
def pureHessian (B : Bilinear n) : Coord n →L[ℂ] Coord n →L[ℂ] ℂ := by
  let Q : Coord n →ₗ[ℝ] (Coord n →L[ℂ] ℂ) :=
    (StrongDual.extendRCLikeₗ (𝕜 := ℂ)).toLinearMap.comp B.toLinearMap
  let F := Q - I • (Q.comp (J n).toLinearMap)
  have hf (v : Coord n) : F (I • v) = I • F v := by
    change Q (J n v) - I • Q (J n (J n v)) = I • (Q v - I • Q (J n v))
    rw [J_sq,map_neg,smul_neg,smul_sub,smul_smul,Complex.I_mul_I]
    have hneg : (-1:ℂ) • Q (J n v) = -Q (J n v) := by
      ext w
      simp
    erw [hneg]
    abel
  let H : Coord n →ₗ[ℂ] (Coord n →L[ℂ] ℂ) :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := by
        intro a v
        change F (a • v) = a • F v
        rw [split_scalar a v,map_add,map_smul,map_smul,hf]
        exact (split_scalar a (F v)).symm }
  exact (1/4 : ℂ) • H.toContinuousLinearMap

theorem pureHessian_re (B : Bilinear n) (w : Coord n) :
    (pureHessian B w w).re = (B w w - B (I • w) (I • w))/4 := by
  change ((1/4 : ℂ) * (((B w w : ℂ) - I * (B w (I • w) : ℂ)) -
    I * ((B (I • w) w : ℂ) - I * (B (I • w) (I • w) : ℂ)))).re = _
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- The holomorphic first- and second-order terms leave precisely the
Hermitian part of the real Taylor polynomial. -/
def taylorPhase (φ : Coord n → ℝ) (x : Coord n) (N : ℕ) (w : Coord n) : ℂ :=
  linearPhase φ x N w + pureHessian (fderiv ℝ (fderiv ℝ φ) x) w w

@[simp] theorem taylorPhase_zero (φ : Coord n → ℝ) (x : Coord n) (N : ℕ) :
    taylorPhase φ x N 0 = 0 := by simp [taylorPhase]

theorem taylorPhase_hol (φ : Coord n → ℝ) (x : Coord n) (N : ℕ) :
    Differentiable ℂ (taylorPhase φ x N) :=
  (linearPhase φ x N).differentiable.add
    ((pureHessian (fderiv ℝ (fderiv ℝ φ) x)).differentiable.clm_apply differentiable_id)

theorem taylorPhase_bound (φ : Coord n → ℝ) (x : Coord n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N w, ‖taylorPhase φ x N w‖ ≤ C * ((N:ℝ) * ‖w‖ + ‖w‖^2) := by
  let H := pureHessian (fderiv ℝ (fderiv ℝ φ) x)
  let C := max ‖fderiv ℝ φ x‖ ‖H‖
  refine ⟨C,le_trans (norm_nonneg _) (le_max_left _ _),fun N w => ?_⟩
  have hq : ‖H w w‖ ≤ ‖H‖ * ‖w‖^2 := by
    rw [sq,← mul_assoc]
    exact (H w).le_opNorm w |>.trans (mul_le_mul_of_nonneg_right (H.le_opNorm w) (norm_nonneg _))
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((linearPhase_norm φ x N w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (hq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))))


/-- Scaled balls lie in a prescribed neighborhood, uniformly in their
directions. -/
theorem scaled_ball_near {V : Set (Coord n)} (hv : V ∈ 𝓝 x) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ w ∈ closedBall (0 : Coord n) R,
      x + (N:ℝ)⁻¹ • w ∈ V := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hv
  have ht : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (R/r)),eventually_gt_atTop (0:ℕ)] with
    N hN hn w hw
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  apply hs
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div,div_lt_iff₀ hp]
  rw [mem_closedBall,dist_zero_right] at hw
  exact hw.trans_lt (by simpa only [mul_comm] using (div_lt_iff₀ hr).mp hN)

theorem scale_norm_square {N : ℕ} (hN : N ≠ 0) (w : Coord n) :
    (N:ℝ)^2 * ‖(N:ℝ)⁻¹ • w‖^2 = ‖w‖^2 := by
  have hp : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [norm_smul,Real.norm_of_nonneg (by positivity),← mul_pow,← mul_assoc,mul_inv_cancel₀ hp,one_mul]

theorem linearPhase_error {N : ℕ} (hN : N ≠ 0) (w : Coord n) {K : ℝ≥0}
    (hd : ∀ z ∈ closedBall x ‖(N:ℝ)⁻¹ • w‖, DifferentiableAt ℝ φ z)
    (hl : LipschitzOnWith K (fderiv ℝ φ) (closedBall x ‖(N:ℝ)⁻¹ • w‖)) :
    |(N:ℝ)^2 * (φ (x + (N:ℝ)⁻¹ • w) - φ x) - (linearPhase φ x N w).re| ≤
      (K:ℝ) * ‖w‖^2 := by
  let v := (N:ℝ)⁻¹ • w
  have hx : x ∈ closedBall x ‖v‖ := mem_closedBall_self (norm_nonneg _)
  have hy : x + v ∈ closedBall x ‖v‖ := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hb (z) (hz : z ∈ closedBall x ‖v‖) :
      ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ (K:ℝ) * ‖v‖ := by
    rw [← dist_eq_norm]
    exact (hl.dist_le_mul z hz x hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) K.coe_nonneg)
  have h := (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le' hd hb hx hy
  rw [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← sq] at h
  have hscale : (N : ℝ)^2 * fderiv ℝ φ x v = (linearPhase φ x N w).re := by
    have hp : (N:ℝ) ≠ 0 := by exact_mod_cast hN
    unfold v
    rw [linearPhase_re,map_smul,smul_eq_mul]
    field_simp
  rw [← hscale,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg (N:ℝ))).trans
  rw [mul_left_comm]
  exact le_of_eq (congrArg ((K:ℝ) * ·) (scale_norm_square hN w))

/-- A C¹,¹ control on the weight gives a uniform quadratic error for the
holomorphic linear correction. The Lipschitz constant is independent of
the rescaling radius. -/
theorem linearPhase_bounded {D : Set (Coord n)} {K : ℝ≥0}
    (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ φ D) (hl : LipschitzOnWith K (fderiv ℝ φ) D)
    (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ w ∈ closedBall (0 : Coord n) R,
      |(N:ℝ)^2 * (φ (x + (N:ℝ)⁻¹ • w) - φ x) - (linearPhase φ x N w).re| ≤
        (K:ℝ) * ‖w‖^2 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hD
  filter_upwards [scaled_ball_near (ball_mem_nhds x hr) R,eventually_gt_atTop (0:ℕ)]
    with N h hn w hw
  have hv := h w hw
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left] at hv
  have hi : closedBall x ‖(N:ℝ)⁻¹ • w‖ ⊆ ball x r :=
    fun _ hz => mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hv)
  exact linearPhase_error hn.ne' w
    (fun z hz => hd.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds (hi hz)) hs))
    (hl.mono (hi.trans hs))


open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

/-- The rescaled real Taylor polynomial splits into the real part of
the holomorphic phase and the model Hermitian quadratic form. -/
theorem taylorPhase_split (φ : Coord n → ℝ) (x : Coord n)
    {N : ℕ} (hN : N ≠ 0) (w : Coord n) :
    (N:ℝ)^2 * (contactPoly φ x 0 (x + (N:ℝ)⁻¹ • w) - φ x) =
      (taylorPhase φ x N w).re + curv φ x w (I • w) / 2 := by
  let v := (N:ℝ)⁻¹ • w
  let B := fderiv ℝ (fderiv ℝ φ) x
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  have ht : contactPoly φ x 0 (x+v) = φ x + fderiv ℝ φ x v + 1/2 * B v v := by
    change φ x + fderiv ℝ φ x (x+v-x) +
      1/2 * (B + (0 : ℝ) • alexForm (Coord n)) (x+v-x) (x+v-x) = _
    simp
  have hj : I • (I • w) = -w := J_sq w
  rw [ht,taylorPhase,Complex.add_re,linearPhase_re,pureHessian_re,curv_apply,hj,map_neg]
  unfold v B
  simp only [map_smul,smul_apply,smul_eq_mul]
  field_simp
  ring

theorem taylorPhase_limit {D : Set (Coord n)}
    (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ φ D)
    (hx : DifferentiableAt ℝ (fderiv ℝ φ) x) (R : ℝ) :
    TendstoUniformlyOn (fun (N : ℕ) w =>
      (N:ℝ)^2 * (φ (x + (N:ℝ)⁻¹ • w) - φ x) - (taylorPhase φ x N w).re)
      (fun w => curv φ x w (I • w) / 2) atTop (closedBall 0 R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / (R^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * R^2 < ε := by
    have ht : δ * (R^2 + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [ht,hδ]
  have ht := (alex_taylor hD hd hx).def hδ
  filter_upwards [scaled_ball_near ht R,eventually_gt_atTop (0:ℕ)] with N h hn w hw
  have hb := h w hw
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖(N:ℝ)⁻¹ • w‖),add_sub_cancel_left] at hb
  let y := x + (N:ℝ)⁻¹ • w
  have hi : curv φ x w (I • w) / 2 -
      ((N:ℝ)^2 * (φ y - φ x) - (taylorPhase φ x N w).re) =
      -((N:ℝ)^2 * (φ y - contactPoly φ x 0 y)) := by
    have hsplit := taylorPhase_split φ x hn.ne' w
    unfold y
    linarith only [hsplit]
  rw [Real.dist_eq,hi,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (sq_nonneg (N:ℝ)))
  rw [mul_left_comm,scale_norm_square hn.ne']
  rw [mem_closedBall,dist_zero_right] at hw
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hδ.le) he

/-- Uniform quadratic model for a weight differentiable in a neighborhood
with differentiable first derivative at the center. -/
theorem exists_taylorPhase {D : Set (Coord n)}
    (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ φ D)
    (hx : DifferentiableAt ℝ (fderiv ℝ φ) x) :
    ∃ P : ℕ → Coord n → ℂ, (∀ N, Differentiable ℂ (P N)) ∧ (∀ N, P N 0 = 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N w, ‖P N w‖ ≤ C * ((N:ℝ) * ‖w‖ + ‖w‖^2)) ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun (N : ℕ) w =>
        (N:ℝ)^2 * (φ (x + (N:ℝ)⁻¹ • w) - φ x) - (P N w).re)
        (fun w => curv φ x w (I • w) / 2) atTop (closedBall 0 R) :=
  ⟨taylorPhase φ x,taylorPhase_hol φ x,taylorPhase_zero φ x,taylorPhase_bound φ x,
    taylorPhase_limit hD hd hx⟩

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
