import ComplexFiberBundle.Geometry.Mabuchi.KahlerFrameDeterminant
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open Polynomial Set
open scoped ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- On polynomials of bounded degree, differentiation at zero is a fixed
linear combination of values in the half interval. -/
theorem half_interval_derivative_bound (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℝ[X], p.natDegree ≤ n → ∀ M : ℝ,
      (∀ s ∈ Icc (0:ℝ) (1/2), |p.eval s| ≤ M) → |p.derivative.eval 0| ≤ K * M := by
  let d : ℝ := 2 * (n + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let v : Fin (n+1) → ℝ := fun i => i.val / d
  have hi : Function.Injective v := by
    intro i j h
    apply Fin.ext
    exact_mod_cast mul_right_cancel₀ hd.ne' ((div_eq_div_iff hd.ne' hd.ne').mp h)
  have hv (i : Fin (n+1)) : v i ∈ Icc (0:ℝ) (1/2) := by
    have hi' : (i.val : ℝ) < n + 1 := by exact_mod_cast i.isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le,(div_le_iff₀ hd).mpr (by unfold d; linarith)⟩
  let L := Lagrange.basis Finset.univ v
  refine ⟨∑ i, |(L i).derivative.eval 0|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro p hp M h
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n+1))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  have he := Lagrange.eq_interpolate (f := p) (s := Finset.univ) hi.injOn hdeg
  have hdv : p.derivative.eval 0 =
      ∑ i, p.eval (v i) * (L i).derivative.eval 0 := by
    conv_lhs => rw [he]
    simp only [Lagrange.interpolate_apply,derivative_sum,derivative_C_mul,
      eval_finsetSum,eval_mul,eval_C,L]
  rw [hdv,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h _ (hv i)) (abs_nonneg _)

variable {n : ℕ}

private def volumeLine (A H : Bilinear n) : ℝ[X] :=
  (∑ σ : Equiv.Perm (Fin n × Bool), C (((Equiv.Perm.sign σ : ℤ) : ℝ)) *
    ∏ i : Fin n, (C (A (axis (σ (i,false))) (axis (σ (i,true)))) +
      X * C (H (axis (σ (i,false))) (axis (σ (i,true)))))) *
    C (((2 : ℝ)^n * (n.factorial : ℝ))⁻¹)

private lemma volumeLine_eval (A H : Bilinear n) (s : ℝ) :
    (volumeLine A H).eval s = volumeCoefficient (A + s • H) := by
  simp only [volumeLine,eval_mul,eval_finsetSum,eval_prod,eval_add,eval_C,eval_X,
    volumeCoefficient,div_eq_mul_inv,add_apply,smul_apply,smul_eq_mul]

private lemma volumeLine_degree (A H : Bilinear n) : (volumeLine A H).natDegree ≤ n := by
  apply (natDegree_mul_C_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      exact natDegree_add_le_of_degree_le (by simp)
        ((natDegree_mul_C_le _ _).trans (by simp))
    _ = n := by simp

private theorem line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A H : E) (f : E → ℝ) (hf : DifferentiableAt ℝ f A) :
    HasDerivAt (fun s : ℝ => f (A + s • H)) (fderiv ℝ f A H) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (affineLineD A H 0) (by simp)

theorem volume_line_deriv (A H : Bilinear n) :
    HasDerivAt (fun s : ℝ => volumeCoefficient (A + s • H))
      (fderiv ℝ volumeCoefficient A H) 0 := by
  exact line_deriv A H volumeCoefficient ((coeffSmooth A).differentiableAt (by simp))

/-- A dimension-only bound for the directional derivative of the true volume
coefficient, using its alternating degree n formula. -/
theorem volume_derivative_bound (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A H : Bilinear n) (M : ℝ),
      (∀ s ∈ Icc (0:ℝ) (1/2), |volumeCoefficient (A + s • H)| ≤ M) →
      |fderiv ℝ volumeCoefficient A H| ≤ K * M := by
  obtain ⟨K,hK,h⟩ := half_interval_derivative_bound n
  refine ⟨K,hK,?_⟩
  intro A H M hm
  have hp := (volumeLine A H).hasDerivAt 0
  simp_rw [volumeLine_eval] at hp
  rw [(volume_line_deriv A H).unique hp]
  exact h _ (volumeLine_degree A H) _ fun s hs => by rw [volumeLine_eval]; exact hm s hs

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
