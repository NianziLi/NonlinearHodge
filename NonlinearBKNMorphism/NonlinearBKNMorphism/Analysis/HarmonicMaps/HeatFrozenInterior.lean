import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianParametrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


/-- The Gaussian weight remains uniformly integrable when the center and
the time parameter vary together in a compact cylinder away from time zero. -/
private theorem moving_gaussian {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), t/2 ≤ s → s ≤ 2*t → ∀ v d : E,
      ‖d‖^2 ≤ 2 + 2*L^2*‖v‖^2 → kernel s v ≤ C * kernel (4*L^2*t) d := by
  let N := fun r : ℝ => (Real.sqrt (4 * Real.pi * r))⁻¹ ^ Module.finrank ℝ E
  let U := 4*L^2*t
  have hp : 0 < U := by unfold U; positivity
  have hn : 0 < N U := by unfold N; positivity
  refine ⟨N (t/2) * Real.exp (1 / (8*L^2*t)) / N U,by unfold N; positivity,?_⟩
  intro s hs hs' v d hd
  have hsp : 0 < s := by linarith
  have hN : N s ≤ N (t/2) := by
    unfold N
    gcongr
  have hv : -‖v‖^2 / (4*s) ≤ -‖v‖^2 / (4*(2*t)) := by
    rw [neg_div,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hs' (by norm_num)))
  have hexp : -‖v‖^2 / (4*s) ≤ 1 / (8*L^2*t) + -‖d‖^2 / (4*U) := by
    apply hv.trans
    unfold U
    field_simp
    linarith only [hd]
  have he := Real.exp_le_exp.mpr hexp
  rw [Real.exp_add] at he
  change N s * _ ≤ _ * (N U * _)
  refine (mul_le_mul hN he (Real.exp_pos _).le (by unfold N; positivity)).trans_eq ?_
  field_simp
  unfold U
  ring_nf

private theorem hessian_size {s : ℝ} (hs : 0 < s) (v a b : E) :
    |fderiv ℝ (fderiv ℝ (kernel s)) v a b| ≤
      ((‖v‖^2 / (4*s^2) + 1 / (2*s)) * kernel s v) * ‖a‖ * ‖b‖ := by
  rw [kernel_hessian hs,abs_mul,abs_of_nonneg (kernel_nonneg _ _)]
  have hb := abs_sub (inner ℝ v a * inner ℝ v b / (4*s^2)) (inner ℝ a b / (2*s))
  rw [abs_div,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 4*s^2),
    abs_of_pos (by positivity : 0 < 2*s)] at hb
  have hu := mul_le_mul (abs_real_inner_le_norm v a) (abs_real_inner_le_norm v b)
    (abs_nonneg _) (by positivity)
  have h := hb.trans (add_le_add (div_le_div_of_nonneg_right hu (by positivity))
    (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)))
  exact (mul_le_mul_of_nonneg_right h (kernel_nonneg _ _)).trans_eq (by ring)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem triangle_sq (x r y : E) (hr : r ∈ Metric.ball x 1) :
    ‖x-y‖^2 ≤ 2 + 2 * ‖r-y‖^2 := by
  have h : ‖x-r‖ < 1 := by rw [norm_sub_rev]; simpa [Metric.mem_ball,dist_eq_norm] using hr
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub x r y).trans (add_le_add_left h.le _)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  nlinarith only [h₂,sq_nonneg (‖r-y‖-1)]

private theorem frozen_size_majorant {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    [MeasurableSpace E] [BorelSpace E] (x : E) :
    ∃ f : E → ℝ, Integrable f ∧ (∀ y, 0 ≤ f y) ∧
      ∀ (y v : E) (s : ℝ), t/2 ≤ s → s ≤ 2*t →
        ‖x-y‖^2 ≤ 2 + 2*L^2*‖v‖^2 → ‖v‖^2 ≤ 2*L^2 + 2*L^2*‖x-y‖^2 →
        ∀ a b : E, |fderiv ℝ (fderiv ℝ (kernel s)) v a b| ≤ f y * ‖a‖ * ‖b‖ := by
  obtain ⟨C,hC,h⟩ := moving_gaussian (E:=E) hL ht
  let U := 4*L^2*t
  have hp : 0 < U := by unfold U; positivity
  let a := (2*L^2 / t^2 + 1/t) * C
  let b := (2*L^2 / t^2) * C
  let f := fun y : E => a * kernel U (x-y) + b * (‖x-y‖^2 * kernel U (x-y))
  have hf : Integrable f := (((kernel_integrable hp).comp_sub_left x).const_mul a).add
    (((kernel_moment 2 hp).comp_sub_left x).const_mul b)
  have hn (y : E) : 0 ≤ f y := by
    have hk := kernel_nonneg U (x-y)
    unfold f a b
    positivity
  refine ⟨f,hf,hn,?_⟩
  intro y v s hs hs' h₁ h₂ u w
  have hsp : 0 < s := by linarith
  have hq : t^2 ≤ 4*s^2 := by nlinarith [sq_nonneg (2*s-t)]
  have hpol : ‖v‖^2 / (4*s^2) + 1/(2*s) ≤
      (2*L^2 + 2*L^2*‖x-y‖^2)/t^2 + 1/t := by
    gcongr
    linarith
  have he : (‖v‖^2 / (4*s^2) + 1/(2*s)) * kernel s v ≤ f y := by
    refine (mul_le_mul hpol (h s hs hs' v (x-y) h₁) (kernel_nonneg _ _) (by positivity)).trans_eq ?_
    unfold f a b U
    ring
  exact (hessian_size hsp v u w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _))

/-- On every interior cylinder a single integrable envelope controls
both the spatial Hessian and the time derivative of the frozen kernel. -/
theorem frozen_interior_bound [MeasurableSpace E] [BorelSpace E] (A : E → E ≃L[ℝ] E)
    {L : ℝ} (hL : 1 ≤ L) (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    {t : ℝ} (ht : 0 < t) (x : E) :
    ∃ H : E → ℝ, Integrable H ∧ ∀ y r : E, r ∈ Metric.ball x 1 → ∀ s : ℝ,
      t/2 ≤ s → s ≤ 2*t →
      ‖fderiv ℝ (fderiv ℝ (fun z => frozen A s z y)) r‖ ≤ H y ∧
      |deriv (fun a => frozen A a r y) s| ≤ H y := by
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨f,hf,hfn,h⟩ := frozen_size_majorant hL' ht x
  obtain ⟨J,hJ,hwt⟩ := weight_bound A hi
  let n := Module.finrank ℝ E
  let K := fun y => J * L^2 * f y
  let Q := fun y => (n : ℝ) * J * f y
  refine ⟨fun y => K y + Q y, (hf.const_mul (J*L^2)).add (hf.const_mul (n*J)),?_⟩
  intro y r hr s hs hs'
  let v := (A y).symm (r-y)
  have hsp : 0 < s := by linarith
  have hin (u : E) : ‖(A y).symm u‖ ≤ L * ‖u‖ :=
    ((A y).symm.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hi y) (norm_nonneg _))
  have h₁ : ‖x-y‖^2 ≤ 2 + 2*L^2*‖v‖^2 := by
    have hv : ‖r-y‖ ≤ L*‖v‖ := by
      have h₀ := (A y).toContinuousLinearMap.le_opNorm v
      rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] at h₀
      exact h₀.trans (mul_le_mul_of_nonneg_right (ha y) (norm_nonneg _))
    have hv' := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [mul_pow] at hv'
    linarith only [triangle_sq x r y hr,hv']
  have h₂ : ‖v‖^2 ≤ 2*L^2 + 2*L^2*‖x-y‖^2 := by
    have hx : x ∈ Metric.ball r 1 := by rwa [Metric.mem_ball,dist_comm,← Metric.mem_ball]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hin (r-y)) 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (triangle_sq r x y hx) (sq_nonneg L)).trans_eq (by ring)
  have hh := h y v s hs hs' h₁ h₂
  have hfy := hfn y
  have hk : 0 ≤ K y := by unfold K; positivity
  have hq : 0 ≤ Q y := by unfold Q; positivity
  have hw : 0 ≤ weight A y := abs_nonneg _
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_right hq : K y ≤ K y + Q y)
    refine ContinuousLinearMap.opNorm_le_bound _ hk fun u => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hk (norm_nonneg _)) fun w => ?_
    rw [Real.norm_eq_abs,frozen_hessian A hsp,abs_mul,abs_of_nonneg hw]
    have hv := hh ((A y).symm u) ((A y).symm w)
    have hm := mul_le_mul (hwt y) hv (abs_nonneg _) hJ
    refine hm.trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
      (hin u) hfy) (hin w) (norm_nonneg _) (by positivity)) hJ).trans_eq (by unfold K; ring)
  · refine le_trans ?_ (le_add_of_nonneg_left hk : Q y ≤ K y + Q y)
    let e := stdOrthonormalBasis ℝ E
    rw [(frozen_time e A hsp r y).deriv,abs_mul,abs_of_nonneg hw]
    have hu : |∑ i, fderiv ℝ (fderiv ℝ (kernel s)) v (e i) (e i)| ≤ n * f y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => show
          |fderiv ℝ (fderiv ℝ (kernel s)) v (e i) (e i)| ≤ f y by
        simpa only [e.orthonormal.1 i,mul_one] using hh (e i) (e i)).trans_eq ?_
      simp [n]
    exact (mul_le_mul (hwt y) hu (abs_nonneg _) hJ).trans_eq (by unfold Q; ring)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
