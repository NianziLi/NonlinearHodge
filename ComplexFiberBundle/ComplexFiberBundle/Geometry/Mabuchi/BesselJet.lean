import ComplexFiberBundle.Geometry.Mabuchi.BesselTests

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : Module.Basis ι ℝ E) {f : E → ℝ}

theorem jet_cons (i : ι) (l : List ι) : jet b (i :: l) f = jet b [i] (jet b l f) := rfl

theorem jet_append (l r : List ι) : jet b (l ++ r) f = jet b l (jet b r f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,jet_cons,ih,jet_cons b i l]

private theorem mixed (hf : Test f) (i j : ι) (x : E) :
    jet b [i] (jet b [j] f) x = fderiv ℝ (fderiv ℝ f) x (b i) (b j) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (b j)).hasFDerivAt.comp x
    (h.differentiable (by simp) x).hasFDerivAt).fderiv) (b i)

theorem jet_single_comm (hf : Test f) (i j : ι) :
    jet b [i] (jet b [j] f) = jet b [j] (jet b [i] f) := by
  funext x
  rw [mixed b hf i j, mixed b hf j i]
  exact hf.1.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem jet_comm (hf : Test f) (i : ι) (l : List ι) :
    jet b [i] (jet b l f) = jet b l (jet b [i] f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [jet_cons b j l, jet_single_comm b (hf.jet b l) i j, ih, jet_cons b j l]

variable [Fintype ι]

theorem jet_shift (hf : Test f) (i : ι) :
    jet b [i] (shift b f) = shift b (jet b [i] f) := by
  funext x
  have h (j : ι) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (jet b [j,j] f) x :=
    (hf.jet b [j,j]).1.differentiable (by simp) x
  change fderiv ℝ (f - lap b f) x (b i) = fderiv ℝ f x (b i) - lap b (jet b [i] f) x
  rw [fderiv_sub (hf.1.differentiable (by simp) x)
    ((hf.lap b).1.differentiable (by simp) x),sub_apply,
    lap_eq_sum, fderiv_sum h, sum_apply]
  apply congrArg (_ - ·)
  exact Finset.sum_congr rfl fun j _ => congrFun (jet_comm b hf i [j,j]) x

theorem jet_shift_iterate (hf : Test f) (i : ι) (n : ℕ) :
    jet b [i] ((shift b)^[n] f) = (shift b)^[n] (jet b [i] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (hf.shift b), jet_shift b hf]

end ComplexFiberBundle.Analysis.Elliptic.Bessel
