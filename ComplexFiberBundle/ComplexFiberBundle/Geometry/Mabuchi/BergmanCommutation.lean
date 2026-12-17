import ComplexFiberBundle.Geometry.Mabuchi.BergmanCalculus
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ}

variable {u v : Coord n → ℂ} {φ : Coord n → ℝ}

theorem real_second (a b : Coord n) (hu : ContDiff ℝ ∞ u) (z : Coord n) :
    fderiv ℝ (fun w => fderiv ℝ u w b) z a = fderiv ℝ (fderiv ℝ u) z a b := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  rw [fderiv_clm_apply hd (differentiableAt_const b)]
  simp

theorem dir_bar (a : Coord n) (j : Fin n) (hu : ContDiff ℝ ∞ u) (z : Coord n) :
    fderiv ℝ (bar j u) z a = (fderiv ℝ (fderiv ℝ u) z a (axis j) +
      Complex.I * fderiv ℝ (fderiv ℝ u) z a (Complex.I • axis j)) / 2 := by
  have h1 := (smooth_dir (axis j) hu).differentiable (by simp) z
  have h2 := (smooth_dir (Complex.I • axis j) hu).differentiable (by simp) z
  have h3 := h2.const_mul Complex.I
  have hd : DifferentiableAt ℝ (fun w => fderiv ℝ u w (axis j) +
      Complex.I * fderiv ℝ u w (Complex.I • axis j)) z := h1.add h3
  unfold bar
  simp only [div_eq_inv_mul]
  rw [fderiv_const_mul hd, fderiv_fun_add h1 h3,
    fderiv_const_mul h2]
  simp only [add_apply, smul_apply, smul_eq_mul, real_second _ _ hu]

theorem bar_bar_comm (l j : Fin n) (hu : ContDiff ℝ ∞ u) :
    bar l (bar j u) = bar j (bar l u) := by
  funext z
  have hs : IsSymmSndFDerivAt ℝ u z := hu.contDiffAt.isSymmSndFDerivAt (by simp)
  change (fderiv ℝ (bar j u) z (axis l) + Complex.I *
    fderiv ℝ (bar j u) z (Complex.I • axis l)) / 2 =
    (fderiv ℝ (bar l u) z (axis j) + Complex.I *
    fderiv ℝ (bar l u) z (Complex.I • axis j)) / 2
  rw [dir_bar _ _ hu, dir_bar _ _ hu,
    dir_bar _ _ hu, dir_bar _ _ hu,
    hs (axis l) (axis j), hs (axis l) (Complex.I • axis j),
    hs (Complex.I • axis l) (axis j), hs (Complex.I • axis l) (Complex.I • axis j)]
  ring

theorem dir_dz (a : Coord n) (j : Fin n) (hu : ContDiff ℝ ∞ u) (z : Coord n) :
    fderiv ℝ (dz j u) z a = (fderiv ℝ (fderiv ℝ u) z a (axis j) -
      Complex.I * fderiv ℝ (fderiv ℝ u) z a (Complex.I • axis j)) / 2 := by
  have h1 := (smooth_dir (axis j) hu).differentiable (by simp) z
  have h2 := (smooth_dir (Complex.I • axis j) hu).differentiable (by simp) z
  have h3 := h2.const_mul Complex.I
  have hd : DifferentiableAt ℝ (fun w => fderiv ℝ u w (axis j) -
      Complex.I * fderiv ℝ u w (Complex.I • axis j)) z := h1.sub h3
  unfold dz
  simp only [div_eq_inv_mul]
  rw [fderiv_const_mul hd, fderiv_fun_sub h1 h3,
    fderiv_const_mul h2]
  simp only [sub_apply, smul_apply, smul_eq_mul, real_second _ _ hu]

theorem bar_dz_comm (l j : Fin n) (hu : ContDiff ℝ ∞ u) :
    bar l (dz j u) = dz j (bar l u) := by
  funext z
  have hs : IsSymmSndFDerivAt ℝ u z := hu.contDiffAt.isSymmSndFDerivAt (by simp)
  change (fderiv ℝ (dz j u) z (axis l) + Complex.I *
    fderiv ℝ (dz j u) z (Complex.I • axis l)) / 2 =
    (fderiv ℝ (bar l u) z (axis j) - Complex.I *
    fderiv ℝ (bar l u) z (Complex.I • axis j)) / 2
  rw [dir_dz _ _ hu, dir_dz _ _ hu,
    dir_bar _ _ hu, dir_bar _ _ hu,
    hs (axis l) (axis j), hs (axis l) (Complex.I • axis j),
    hs (Complex.I • axis l) (axis j), hs (Complex.I • axis l) (Complex.I • axis j)]
  ring

theorem bar_neg_add (l : Fin n) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (z : Coord n) :
    bar l (fun w => -u w + v w) z = -bar l u z + bar l v z := by
  have h1 : DifferentiableAt ℝ (fun w => -u w) z := hu.neg.differentiable (by simp) z
  have h2 := hv.differentiable (by simp) z
  simp only [bar, fderiv_fun_add h1 h2, fderiv_fun_neg, add_apply, neg_apply]
  ring

theorem bar_adj_comm (l j : Fin n) (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u) :
    bar l (adj φ j u) =
      fun z => adj φ j (bar l u) z + hessian φ j l z * u z := by
  have hp := smooth_dz j (smooth_real hφ)
  funext z
  unfold adj hessian
  rw [bar_neg_add l (smooth_dz j hu) (hp.mul hu),
    bar_mul l (hp.differentiable (by simp) z) (hu.differentiable (by simp) z),
    bar_dz_comm l j hu, bar_dz_comm l j (smooth_real hφ)]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
