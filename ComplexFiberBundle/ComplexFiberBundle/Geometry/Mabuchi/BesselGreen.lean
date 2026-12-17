import ComplexFiberBundle.Geometry.Mabuchi.BesselJet

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    {f g : E → ℝ}

def pair (f g : E → ℝ) := ∫ x, f x * g x ∂μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] in
theorem pair_comm (f g : E → ℝ) : pair μ f g = pair μ g f := by
  unfold pair
  simp_rw [mul_comm (f _) (g _)]

omit [FiniteDimensional ℝ E] in
theorem integrable_pair (hf : Test f) (hg : Test g) :
    Integrable (fun x => f x * g x) μ :=
  (hf.1.continuous.mul hg.1.continuous).integrable_of_hasCompactSupport hf.2.mul_right

omit [Fintype ι] in
theorem pair_deriv (hf : Test f) (hg : Test g) (i : ι) :
    pair μ f (jet b [i] g) = -pair μ (jet b [i] f) g :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := b i)
    (integrable_pair μ (hf.jet b [i]) hg)
    (integrable_pair μ hf (hg.jet b [i])) (integrable_pair μ hf hg)
    (fun x _ => hf.1.differentiable (by simp) x) (fun x _ => hg.1.differentiable (by simp) x)

/-- Integration by parts for the shifted Laplacian. -/
theorem pair_shift (hf : Test f) (hg : Test g) :
    pair μ f (shift b g) = pair μ f g + ∑ i, pair μ (jet b [i] f) (jet b [i] g) := by
  have h : pair μ f (lap b g) = -∑ i, pair μ (jet b [i] f) (jet b [i] g) := by
    change (∫ x, f x * ∑ i, jet b [i,i] g x ∂μ) = _
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_pair μ hf (hg.jet b [i,i])),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => pair_deriv b μ hf (hg.jet b [i]) i
  change (∫ x, f x * (g x - lap b g x) ∂μ) = _
  simp_rw [mul_sub]
  rw [integral_sub (integrable_pair μ hf hg) (integrable_pair μ hf (hg.lap b))]
  change pair μ f g - pair μ f (lap b g) = _
  rw [h,sub_neg_eq_add]

theorem shift_symmetric (hf : Test f) (hg : Test g) :
    pair μ (shift b f) g = pair μ f (shift b g) := by
  rw [pair_comm, pair_shift b μ hg hf, pair_shift b μ hf hg, pair_comm μ g f]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => pair_comm μ _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.shift_iterate (hf : Test f) (n : ℕ) : Test ((Bessel.shift b)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.shift b

/-- After moving one factor by parts, the energy splits into a lower order term
and the energies of all first coordinate derivatives. -/
theorem pair_iterate (hf : Test f) (n : ℕ) :
    pair μ f ((shift b)^[n+1] f) =
      pair μ f ((shift b)^[n] f) +
      ∑ i, pair μ (jet b [i] f) ((shift b)^[n] (jet b [i] f)) := by
  rw [Function.iterate_succ_apply',pair_shift b μ hf (hf.shift_iterate b n)]
  simp_rw [jet_shift_iterate b hf]

end ComplexFiberBundle.Analysis.Elliptic.Bessel
