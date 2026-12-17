import ComplexFiberBundle.Geometry.Mabuchi.BesselGreen

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ}

theorem pair_iterate_nonneg (hf : Test f) (n : ℕ) :
    0 ≤ pair μ f ((shift b)^[n] f) := by
  induction n generalizing f with
  | zero => exact integral_nonneg fun x => mul_self_nonneg (f x)
  | succ n ih =>
    rw [pair_iterate b μ hf]
    exact add_nonneg (ih hf) (Finset.sum_nonneg fun i _ => ih (hf.jet b [i]))

/-- Each ordered derivative contributes a nonnegative summand in the
expansion of the energy of the corresponding power of the shifted Laplacian. -/
theorem pair_jet_le (hf : Test f) (n : ℕ) (l : List ι) (hl : l.length ≤ n) :
    pair μ (jet b l f) (jet b l f) ≤ pair μ f ((shift b)^[n] f) := by
  induction n generalizing f l with
  | zero =>
    have h : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact le_rfl
  | succ n ih =>
    rw [pair_iterate b μ hf]
    have hn (i : ι) (_ : i ∈ Finset.univ) :=
      pair_iterate_nonneg b μ (hf.jet b [i]) n
    cases l with
    | nil =>
      exact (ih hf [] (Nat.zero_le n)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg hn))
    | cons i l =>
      rw [jet_cons, jet_comm b hf i l]
      exact (ih (hf.jet b [i]) l (Nat.le_of_succ_le_succ hl)).trans
        ((Finset.single_le_sum hn (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left (pair_iterate_nonneg b μ hf n)))

omit [FiniteDimensional ℝ E] in
theorem lpNorm_two_pair (hf : Test f) :
    lpNorm f 2 μ = Real.sqrt (pair μ f f) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num) (hf.memLp μ).aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  have h (x : E) : ‖f x‖ ^ (2 : ℝ) = f x * f x := by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
  have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [hp, h, one_div, pair]

/-- The L² norm of each coordinate derivative of order at most four is at most
the L² norm of the square of the shifted Laplacian. -/
theorem jet_le_op (hf : Test f) (l : List ι) (hl : l.length ≤ 4) :
    lpNorm (jet b l f) 2 μ ≤ lpNorm (op b f) 2 μ := by
  rw [lpNorm_two_pair μ (hf.jet b l), lpNorm_two_pair μ (hf.op b)]
  apply Real.sqrt_le_sqrt
  apply (pair_jet_le b μ hf 4 l hl).trans_eq
  have h := hf.shift b
  exact ((shift_symmetric b μ h (hf.op b)).trans
    (shift_symmetric b μ hf ((hf.op b).shift b))).symm

end ComplexFiberBundle.Analysis.Elliptic.Bessel
