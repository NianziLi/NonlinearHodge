import NonlinearBKNMorphism.Analysis.Integration.BalancedGluing

/-!
# Differentiability of the normalized root

No regularity of a choice of eigenvectors or unitary frame is needed.
The normalized density and metric have the same differentiability as
the bivector density and the complex structure, by determinant and
adjugate formulas in a fixed basis.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.PositiveBivector
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {r : ℕ∞ω} {m : ℕ}

private theorem finiteProduct {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (h : ∀ i, ContDiffAt ℝ r (f i) x) :
    ContDiffAt ℝ r (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      (contDiffAt_const (𝕜 := ℝ) (n := r) (x := x) (c := (1 : ℝ)))
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem det_regular {M : E → Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ i j, ContDiffAt ℝ r (fun y => M y i j) x) :
    ContDiffAt ℝ r (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (finiteProduct _ (fun i y => M y (σ i) i) (fun i => h _ _))

theorem inv_regular {M : E → Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ i j, ContDiffAt ℝ r (fun y => M y i j) x)
    (hne : (M x).det ≠ 0) (i j : Fin m) :
    ContDiffAt ℝ r (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((det_regular h).inv hne).mul
  apply det_regular (M := fun y => (M y).updateRow j (Pi.single i 1))
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne ha]
    exact h _ _

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {b : Module.Basis (Fin m) ℝ B} {J : E → B →L[ℝ] B}
    (P : ∀ y, PositiveBivector b (J y))
    (h : ∀ i j, ContDiffAt ℝ r (fun y => (P y).D i j) x)

include h

theorem density_regular : ContDiffAt ℝ r (fun y => (P y).density) x :=
  (det_regular (M := fun y => (P y).matrix) h).rpow_const_of_ne (P x).det_positive.ne'

theorem fundamental_regular (i j : Fin m) :
    ContDiffAt ℝ r (fun y => (P y).root.fundamental i j) x := by
  simp_rw [fundamental_eq_inverse, Matrix.transpose_apply]
  apply inv_regular (M := fun y => (P y).root.matrix) _ (P x).root.det_positive.ne'
  intro a b
  exact ((density_regular P h).inv (P x).density_positive.ne').mul (h a b)

theorem imaginary_regular {u v : E → B}
    (hu : ContDiffAt ℝ r u x) (hv : ContDiffAt ℝ r v x) :
    ContDiffAt ℝ r (fun y => ((P y).root.metric.form (u y) (v y)).im) x := by
  have eq (y : E) : ((P y).root.metric.form (u y) (v y)).im =
      ∑ j, ∑ i, b.repr (v y) j * (b.repr (u y) i * (P y).root.fundamental i j) := by
    conv_lhs => rw [← b.sum_repr (u y), ← b.sum_repr (v y)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Complex.im_sum,
      Complex.real_smul, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
      add_zero, Finset.mul_sum, fundamental, Matrix.of_apply]
  simp_rw [eq]
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  intro i _
  exact ((b.coord j).toContinuousLinearMap.contDiff.contDiffAt.comp _ hv).mul
    (((b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp _ hu).mul
      (fundamental_regular P h i j))

theorem metric_regular (hJ : ContDiffAt ℝ r J x) {u v : E → B}
    (hu : ContDiffAt ℝ r u x) (hv : ContDiffAt ℝ r v x) :
    ContDiffAt ℝ r (fun y => (P y).root.metric.form (u y) (v y)) x := by
  have hi := imaginary_regular P h hu hv
  have hr : ContDiffAt ℝ r (fun y => ((P y).root.metric.form (u y) (v y)).re) x := by
    have hr' := imaginary_regular P h hu (hJ.clm_apply hv)
    have eq (y) : ((P y).root.metric.form (u y) (J y (v y))).im =
        ((P y).root.metric.form (u y) (v y)).re := by
      change ((P y).root.metric.form (u y) ((J y).toLinearMap (v y))).im = _
      rw [(P y).root.metric.linear_I, Complex.I_mul_im]
    simp_rw [eq] at hr'
    exact hr'
  have e := ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hr).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hi).mul
      (contDiffAt_const (c := Complex.I))))
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.re_add_im] using! e

end NonlinearBKNMorphism.Bochner.PositiveBivector
