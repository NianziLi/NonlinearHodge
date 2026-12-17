import ComplexFiberBundle.Analysis.Elliptic.HitchinReductionLocalSolution
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinAnalyticHolonomy

/-! # Analytic dependence of the Chern–Singer and flat connections -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice.StrongMetricResidual

variable {P A U F N : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  (model : StrongMetricResidual P A U F)

/-- In a reference connection chart, the Chern–Singer correction is
(k^{-1}\partial k) and the Higgs contribution is the sum with its
Cartan conjugate. The linear map `scale` is multiplication by
(1/(2i)) in the complex connection space. -/
def flatConnection (reference : P → U) (cartan : A →L[ℝ] U →L[ℝ] U)
    (scale : U →L[ℝ] U) (j : P) (k : A) : U :=
  reference j + model.leftMul (Ring.inverse k) (model.covariant10 j k) +
    scale (model.higgs j + cartan k (model.higgs j))

omit [CompleteSpace A] [CompleteSpace U] in
/-- With the same harmonic metric, the Higgs reflection reverses the
nonunitary term of the flat connection. -/
theorem negateHiggs_flatConnection
    (reference : P → U) (cartan : A →L[ℝ] U →L[ℝ] U) (scale : U →L[ℝ] U)
    (j : P) (k : A) :
    model.negateHiggs.flatConnection reference cartan scale j k =
      reference j + model.leftMul (Ring.inverse k) (model.covariant10 j k) -
        scale (model.higgs j + cartan k (model.higgs j)) := by
  simp only [flatConnection,negateHiggs,map_neg,← neg_add,sub_eq_add_neg]

/-- Analyticity of the flat connection follows from that of the metric
in the operator norms and of the fixed-reference coefficients. -/
theorem analyticAt_flatConnection
    (reference : P → U) (cartan : A →L[ℝ] U →L[ℝ] U) (scale : U →L[ℝ] U)
    {j : P} {metric : P → A} (hk : AnalyticAt ℝ metric j) (unit : IsUnit (metric j))
    (hReference : AnalyticAt ℝ reference j)
    (hCovariant : AnalyticAt ℝ model.covariant10 j)
    (hHiggs : AnalyticAt ℝ model.higgs j) :
    AnalyticAt ℝ (fun p => model.flatConnection reference cartan scale p (metric p)) j := by
  have hInv : ContDiffAt ℝ ω (fun p => Ring.inverse (metric p)) j :=
    (show ContDiffAt ℝ ω Ring.inverse (metric j) from unit.unit_spec ▸
      contDiffAt_ringInverse ℝ unit.unit).comp j hk.contDiffAt
  have hLeft := model.leftMul.contDiff.contDiffAt.comp j hInv
  have hCorrection := hLeft.clm_apply (hCovariant.contDiffAt.clm_apply hk.contDiffAt)
  have hCartan := cartan.contDiff.contDiffAt.comp j (hk.contDiffAt (n := ω))
  have hHiggs' := hHiggs.contDiffAt.add (hCartan.clm_apply hHiggs.contDiffAt)
  have hScale := scale.contDiff.contDiffAt.comp j hHiggs'
  exact ((hReference.contDiffAt.add hCorrection).add hScale).analyticAt

/-- The flat connection built from an analytic harmonic metric gives
analytic matrix monodromy on the chosen generating loops. -/
theorem analyticAt_harmonicMonodromy
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    (reference : P → U) (cartan : A →L[ℝ] U →L[ℝ] U) (scale : U →L[ℝ] U)
    {j : P} {metric : P → A} (hk : AnalyticAt ℝ metric j) (unit : IsUnit (metric j))
    (hReference : AnalyticAt ℝ reference j)
    (hCovariant : AnalyticAt ℝ model.covariant10 j)
    (hHiggs : AnalyticAt ℝ model.higgs j)
    {m : ℕ} (loops : Fin m → List (U →L[ℝ] C(RelativeHolonomy.Time,M))) :
    AnalyticAt ℝ (fun p i => RelativeHolonomy.pathTransport
      ((loops i).map fun L => L (model.flatConnection reference cartan scale p (metric p)))) j :=
  RelativeHolonomy.analyticAt_monodromyCoordinates
    (model.analyticAt_flatConnection reference cartan scale hk unit hReference hCovariant hHiggs)
    loops

variable [CompleteSpace P] [CompleteSpace N] [CompleteSpace F]

omit [CompleteSpace U] in
/-- Analytic form of the parameter-dependent Hitchin equation, obtained
by applying the analytic implicit function theorem to the exponential
residual with its Sobolev inverse. -/
theorem exists_analytic_exponential_metric
    {H W S : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (generator : N →L[ℝ] A)
    (hCovariant : ContDiffAt ℝ ω model.covariant10 0)
    (hDbar : ContDiffAt ℝ ω model.dbar 0)
    (hCurvature : ContDiffAt ℝ ω model.curvature 0)
    (hHiggs : ContDiffAt ℝ ω model.higgs 0)
    (hHiggsAdjoint : ContDiffAt ℝ ω model.higgsAdjoint 0)
    (covariant_one : model.covariant10 0 1 = 0)
    (left_one : ∀ u, model.leftMul 1 u = u)
    (right_one : model.rightMul (model.higgsAdjoint 0) 1 = model.higgsAdjoint 0)
    (atZero : model.residual 0 1 = 0)
    (comparison : MetricSobolevComparison ((model.metricLinearization 0).comp generator) H W S) :
    ∃ correction : P → N, correction 0 = 0 ∧ AnalyticAt ℝ correction 0 ∧
      AnalyticAt ℝ (fun j => NormedSpace.exp (generator (correction j))) (0 : P) ∧
      (∀ᶠ j in 𝓝 (0 : P), model.exponentialResidual generator (j,correction j) = 0) ∧
      (∀ᶠ p : P × N in 𝓝 (0,0), model.exponentialResidual generator p = 0 ↔ p.2 = correction p.1) := by
  obtain ⟨_,correction,hB,h0,hSmooth,_,solved,unique⟩ :=
    model.exists_exponential_metric_solution generator (n := ω) (by simp)
      hCovariant hDbar hCurvature hHiggs hHiggsAdjoint covariant_one left_one right_one atZero comparison
  refine ⟨correction,h0,hSmooth.analyticAt,?_,solved,unique⟩
  have h : AnalyticAt ℝ (NormedSpace.exp : A → A) (generator (correction 0)) := by
    rw [h0,map_zero]
    exact NormedSpace.exp_analytic (𝕂 := ℝ) 0
  have hGen : ContDiffAt ℝ ω (fun j => generator (correction j)) 0 :=
    generator.contDiff.contDiffAt.comp _ hSmooth
  exact h.comp (f := fun j => generator (correction j)) hGen.analyticAt

end NonlinearHodge.PaperGeometry.HitchinSlice.StrongMetricResidual
