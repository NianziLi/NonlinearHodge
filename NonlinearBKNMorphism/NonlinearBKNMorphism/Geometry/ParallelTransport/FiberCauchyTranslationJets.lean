import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberDolbeaultHomotopy
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Real derivatives of translated Cauchy–Green integrals

There is no loss of derivatives in the Cauchy–Green integration itself.
The directions can have arbitrary real transverse components.
-/

noncomputable section
open Complex Set Filter
open scoped ContDiff Topology
open NonlinearHodge.PaperGeometry.CauchyGreen
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NzLean.HolomorphicConnections.FiberHomotopy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ProperSpace E] {f g : E → ℂ} {R M : ℝ}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ProperSpace E] in
private theorem test_bar (hf : ContDiff ℝ ∞ f) (v x : E) :
    bar 1 (fun z : ℂ => f (x + z.re • v)) 0 =
      (2:ℂ)⁻¹ • fderiv ℝ f x v := by
  let p (z : ℂ) := x + z.re • v
  have hp : HasFDerivAt p (reCLM.smulRight v) 0 :=
    (reCLM.hasFDerivAt.smul_const v).const_add x
  change dbar (f ∘ p) 0 1 = _
  rw [dbar, fderiv_comp _ (hf.differentiable (by simp) _) hp.differentiableAt,
    hp.fderiv,antiPart_apply]
  simp [p]

theorem fderiv_T (hf : ContDiff ℝ ∞ f) (R : ℝ) (e v x : E) :
    fderiv ℝ (T R e f) x v = T R e (fun y => fderiv ℝ f y v) x := by
  let F := fun p : ℂ × ℂ => f (x + p.1.re • v + p.2 • e)
  have hF : ContDiff ℝ ∞ F :=
    hf.comp ((contDiff_const.add ((reCLM.contDiff.comp contDiff_fst).smul
      contDiff_const)).add (contDiff_snd.smul contDiff_const))
  have hs := smooth_parameterPrimitive hF R
  apply mul_left_cancel₀ (show (2:ℂ)⁻¹ ≠ 0 from by simp)
  change (2:ℂ)⁻¹ • fderiv ℝ (T R e f) x v =
    (2:ℂ)⁻¹ • T R e (fun y => fderiv ℝ f y v) x
  rw [← test_bar (smooth_T hf R e) v x, ← T_smul]
  change dbar (fun z : ℂ => parameterPrimitive F R (z,0)) 0 1 =
    primitive (fun w => (2:ℂ)⁻¹ • fderiv ℝ f (x + w • e) v) R 0
  rw [dbar_baseSlice (hs.differentiable (by simp) _), dbar_parameterPrimitive_base hF]
  apply congrArg (fun g => primitive g R 0)
  funext w
  change bar 1 (fun z : ℂ => f (x + z.re • v + w • e)) 0 = _
  simp_rw [add_right_comm x _ (w • e)]
  exact test_bar hf v _

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ProperSpace E] in
private theorem jet_succ (hf : ContDiff ℝ ∞ f) (x : E)
    {n : ℕ} (m : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) f x m =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ f y (m (Fin.last n))) x (Fin.init m) := by
  rw [iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_clm_apply_const_apply (contDiff_infty_iff_fderiv.mp hf).2 (by simp)]

theorem jet_T (hf : ContDiff ℝ ∞ f) (R : ℝ) (e x : E) (n : ℕ) (m : Fin n → E) :
    iteratedFDeriv ℝ n (T R e f) x m =
      T R e (fun y => iteratedFDeriv ℝ n f y m) x := by
  induction n generalizing f with
  | zero => simp only [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [jet_succ (smooth_T hf R e)]
    simp_rw [jet_succ hf, fderiv_T hf]
    exact ih ((contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const) _

theorem norm_jet_T (hf : ContDiff ℝ ∞ f) (hR : 0 ≤ R) (hM : 0 ≤ M) (e x : E)
    (n : ℕ) (hb : ∀ z : ℂ, ‖iteratedFDeriv ℝ n f (x + z • e)‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (T R e f) x‖ ≤ 2 * R * M := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [jet_T hf,mul_assoc (2*R)]
  apply T_norm hR
  intro z
  exact ((iteratedFDeriv ℝ n f _).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (hb z) (by positivity))

section Scalar
omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ProperSpace E]

/-- A bound at a point for all real derivatives through order k. -/
def Jet (k : ℕ) (M : ℝ) (f : E → ℂ) (x : E) : Prop :=
  ∀ n : ℕ, n ≤ k → ‖iteratedFDeriv ℝ n f x‖ ≤ M

variable {k : ℕ} {A : ℝ} {x : E}

theorem Jet.mono (h : Jet k M f x) (hMA : M ≤ A) : Jet k A f x :=
  fun n hn => (h n hn).trans hMA

theorem jet_zero (hM : 0 ≤ M) : Jet k M (fun _ : E => 0) x := by
  intro n _
  simpa only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero] using hM

theorem Jet.congr (h : Jet k M f x) (e : f =ᶠ[𝓝 x] g) : Jet k M g x := by
  intro n hn
  rw [← (e.iteratedFDeriv ℝ n).eq_of_nhds]
  exact h n hn

theorem Jet.add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hu : Jet k A f x) (hv : Jet k M g x) : Jet k (A + M) (fun y => f y + g y) x := by
  intro n hn
  change ‖iteratedFDeriv ℝ n (f+g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hu n hn) (hv n hn))

theorem Jet.mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hu : Jet k A f x) (hv : Jet k M g x) :
    Jet k (2^k * A * M) (fun y => f y * g y) x := by
  have hA := (norm_nonneg _).trans (hu 0 (Nat.zero_le _))
  have hM := (norm_nonneg _).trans (hv 0 (Nat.zero_le _))
  intro n hn
  refine (norm_iteratedFDeriv_mul_le hf hg x (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A * M := by
      apply Finset.sum_le_sum
      intro i hi
      have hik := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu i hik) (by positivity))
        (hv _ ((Nat.sub_le n i).trans hn)) (norm_nonneg _) (by positivity)
    _ = 2 ^ n * A * M := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,Nat.sum_range_choose]
      simp
    _ ≤ 2 ^ k * A * M := by
      gcongr
      norm_num

end Scalar

private def antiOne : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1:ℂ) + I • ContinuousLinearMap.apply ℝ ℂ I)

private theorem norm_antiOne : ‖antiOne‖ ≤ 1 := by
  refine antiOne.opNorm_le_bound zero_le_one ?_
  intro A
  have h := norm_add_le (A 1) (I • A I)
  have h₁ := A.le_opNorm 1
  have h₂ := A.le_opNorm I
  rw [norm_one,mul_one] at h₁
  rw [norm_I,mul_one] at h₂
  rw [norm_smul, norm_I, one_mul] at h
  change ‖(2:ℂ)⁻¹ • (A 1 + I • A I)‖ ≤ _
  rw [norm_smul,norm_inv,Complex.norm_two]
  linarith only [h,h₁,h₂]

theorem jet_bar_one {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) {k : ℕ} {z : ℂ}
    (h : Jet (k+1) M χ z) : Jet k M (bar 1 χ) z := by
  have eq : bar 1 χ = antiOne ∘ fderiv ℝ χ := by
    funext y
    rw [bar,dbar,antiPart_apply,smul_eq_mul I (1:ℂ),mul_one]
    rfl
  rw [eq]
  intro n hn
  refine (antiOne.norm_iteratedFDeriv_comp_left
    (contDiff_infty_iff_fderiv.mp hχ).2.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) norm_antiOne).trans (h _ (Nat.succ_le_succ hn))

omit [ProperSpace E] in
theorem jet_proj {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) {k : ℕ} {D : ℝ}
    (hD : 1 ≤ D) (π : E →L[ℂ] ℂ) (hπ : ‖π‖ ≤ D) {x : E}
    (h : Jet k M χ (π x)) : Jet k (M * D^k) (χ ∘ π) x := by
  intro n hn
  let p := π.restrictScalars ℝ
  change ‖iteratedFDeriv ℝ n (χ ∘ p) x‖ ≤ _
  rw [p.iteratedFDeriv_comp_right hχ x (by simp)]
  refine ((iteratedFDeriv ℝ n χ (p x)).norm_compContinuousLinearMap_le _).trans ?_
  have hM := (norm_nonneg _).trans (h n hn)
  refine mul_le_mul (h n hn) ?_ (by positivity) hM
  simp only [p,ContinuousLinearMap.norm_restrictScalars,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]
  exact (pow_le_pow_left₀ (norm_nonneg _) hπ n).trans (pow_le_pow_right₀ hD hn)

omit [ProperSpace E] [IsScalarTower ℝ ℂ E] in
/-- Equality up to the boundary of a fiber cylinder is enough to
identify all the derivatives there. Approach the boundary radially. -/
theorem jet_cylinder_congr {r : ℝ} (hr : 0 < r) (π : E →L[ℂ] ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ x, ‖π x‖ ≤ r → f x = g x) {x : E} (hx : ‖π x‖ ≤ r) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have closed := isClosed_eq (hf.continuous_iteratedFDeriv (m := n) (by simp))
    (hg.continuous_iteratedFDeriv (m := n) (by simp))
  have hp : Tendsto (fun t : ℝ => (t:ℂ) • x) (𝓝[<] 1) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => (t:ℂ) • x) :=
      continuous_ofReal.smul continuous_const
    simpa only [ofReal_one,one_smul] using (hc.continuousWithinAt
      (s := Iio (1:ℝ)) (x := 1)).tendsto
  apply closed.mem_of_tendsto hp
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  have hπ : ‖π ((t:ℂ) • x)‖ < r := by
    rw [map_smul,norm_smul,norm_real,Real.norm_eq_abs, abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left hx ht.1.le).trans_lt (mul_lt_of_lt_one_left hr ht.2)
  have eq : f =ᶠ[𝓝 ((t:ℂ) • x)] g := by
    filter_upwards [(π.continuous.continuousAt.norm.eventually (gt_mem_nhds hπ))] with y hy
    exact h y (le_of_lt hy)
  exact (eq.iteratedFDeriv ℝ n).eq_of_nhds


end NzLean.HolomorphicConnections.FiberHomotopy
