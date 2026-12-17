import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The Hitchin metric equation in Banach-algebra coordinates -/

noncomputable section

open scoped ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {P A U F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operators in CTW (4.11), using a fixed reference reduction and
norms for which the two differential operators and the mixed products
are bounded. The zero-, one- and two-form spaces can have different
Sobolev orders. -/
structure StrongMetricResidual (P A U F : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  covariant10 : P → A →L[ℝ] U
  dbar : P → U →L[ℝ] F
  curvature : P → F
  higgs : P → U
  higgsAdjoint : P → U
  leftMul : A →L[ℝ] U →L[ℝ] U
  rightMul : U →L[ℝ] A →L[ℝ] U
  bracket : U →L[ℝ] U →L[ℝ] F

namespace StrongMetricResidual

variable (model : StrongMetricResidual P A U F)

def residual (j : P) (k : A) : F :=
  model.dbar j (model.leftMul (Ring.inverse k) (model.covariant10 j k)) + model.curvature j +
    model.bracket (model.higgs j) (model.leftMul (Ring.inverse k) (model.rightMul (model.higgsAdjoint j) k))

/-- Keep the holomorphic structure and negate both Higgs coefficients. -/
def negateHiggs : StrongMetricResidual P A U F :=
  { model with
    higgs := fun j => -model.higgs j
    higgsAdjoint := fun j => -model.higgsAdjoint j }

@[simp] theorem negateHiggs_residual (j : P) (k : A) :
    model.negateHiggs.residual j k = model.residual j k := by
  simp only [residual,negateHiggs,map_neg,ContinuousLinearMap.neg_apply,neg_neg]

/-- Smoothness of the local residual follows from smooth dependence of
the reference operators on the base configuration, boundedness of the
products, and Banach-algebra inversion at the metric coefficient. -/
theorem contDiffAt_residual [CompleteSpace A]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : WithTop ℕ∞}
    {z : Z} {j : Z → P} {k : Z → A}
    (hj : ContDiffAt ℝ n j z) (hk : ContDiffAt ℝ n k z) (unit : IsUnit (k z))
    (hCovariant : ContDiffAt ℝ n model.covariant10 (j z))
    (hDbar : ContDiffAt ℝ n model.dbar (j z))
    (hCurvature : ContDiffAt ℝ n model.curvature (j z))
    (hHiggs : ContDiffAt ℝ n model.higgs (j z))
    (hHiggsAdjoint : ContDiffAt ℝ n model.higgsAdjoint (j z)) :
    ContDiffAt ℝ n (fun w => model.residual (j w) (k w)) z := by
  have hInv : ContDiffAt ℝ n (fun w => Ring.inverse (k w)) z :=
    (show ContDiffAt ℝ n Ring.inverse (k z) from unit.unit_spec ▸
      contDiffAt_ringInverse ℝ unit.unit).comp z hk
  have hLeft := model.leftMul.contDiff.contDiffAt.comp z hInv
  have hFirst := (hLeft.clm_apply ((hCovariant.comp z hj).clm_apply hk))
  have hRight := (model.rightMul.contDiff.contDiffAt.comp z (hHiggsAdjoint.comp z hj)).clm_apply hk
  have hBracket := model.bracket.contDiff.contDiffAt.comp z (hHiggs.comp z hj)
  exact (((hDbar.comp z hj).clm_apply hFirst).add (hCurvature.comp z hj)).add
    (hBracket.clm_apply (hLeft.clm_apply hRight))

/-- The vertical operator at the identity metric in the reference frame. -/
def metricLinearization (j : P) : A →L[ℝ] F :=
  (model.dbar j).comp (model.covariant10 j) + (model.bracket (model.higgs j)).comp
    (model.rightMul (model.higgsAdjoint j) - model.leftMul.flip (model.higgsAdjoint j))

/-- The Fréchet derivative in the metric coordinate at the reference
reduction. Differentiating conjugation gives the difference between
right and left multiplication by the infinitesimal metric. -/
theorem residual_hasFDerivAt_metric [CompleteSpace A] (j : P)
    (covariant_one : model.covariant10 j 1 = 0)
    (left_one : ∀ u, model.leftMul 1 u = u)
    (right_one : model.rightMul (model.higgsAdjoint j) 1 = model.higgsAdjoint j) :
    HasFDerivAt (model.residual j) (model.metricLinearization j) 1 := by
  have hInv : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.id ℝ A)) (1 : A) := by
    convert hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Aˣ) using 1
    ext a
    simp [ContinuousLinearMap.mulLeftRight]
  have hLeft := model.leftMul.hasFDerivAt.comp 1 hInv
  have hFirst := (model.dbar j).hasFDerivAt.comp 1
    (hLeft.clm_apply (model.covariant10 j).hasFDerivAt)
  have hSecond := (model.bracket (model.higgs j)).hasFDerivAt.comp 1
    (hLeft.clm_apply (model.rightMul (model.higgsAdjoint j)).hasFDerivAt)
  refine ((hFirst.add_const (model.curvature j)).add hSecond).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro a
  simp [metricLinearization, covariant_one, left_one, right_one, sub_eq_add_neg]

theorem residual_hasDerivAt_metric [CompleteSpace A] (j : P) (v : A)
    (covariant_one : model.covariant10 j 1 = 0)
    (left_one : ∀ u, model.leftMul 1 u = u)
    (right_one : model.rightMul (model.higgsAdjoint j) 1 = model.higgsAdjoint j) :
    HasDerivAt (fun t : ℝ => model.residual j (1 + t • v))
      (model.dbar j (model.covariant10 j v) +
       model.bracket (model.higgs j)
         (model.rightMul (model.higgsAdjoint j) v - model.leftMul v (model.higgsAdjoint j))) 0 := by
  have hPath : HasDerivAt (fun t : ℝ => 1 + t • v) v 0 := by
    simpa using HasDerivAt.const_add (1 : A) ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hMetric := model.residual_hasFDerivAt_metric j covariant_one left_one right_one
  have h := hMetric.comp_hasDerivAt_of_eq (0 : ℝ) hPath (by simp)
  simpa [metricLinearization, Function.comp_def] using h

end StrongMetricResidual

end NonlinearHodge.PaperGeometry.HitchinSlice
