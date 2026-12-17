import ComplexFiberBundle.Analysis.Elliptic.HitchinReductionResidual
import ComplexFiberBundle.Analysis.Elliptic.HitchinReductionRegularity
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinMetricLinearization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Solving the Hitchin metric equation in exponential coordinates -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section GreenComparison

variable {N F H W S : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Data comparing a strong metric derivative with its weak energy operator.
The Green identity is tested only on the strong domain. -/
structure MetricSobolevComparison (M : N →L[ℝ] F) (H W S : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S] [NormedSpace ℝ S] where
  includeDomain : N →L[ℝ] H
  includeTarget : F →L[ℝ] H
  domain_injective : Function.Injective includeDomain
  target_injective : Function.Injective includeTarget
  dense : DenseRange includeDomain
  D : H →L[ℝ] W
  J : H →L[ℝ] S
  compact : IsCompactOperator J
  C : NNReal
  estimate : ∀ v, ‖includeDomain v‖ ≤ C * (‖D (includeDomain v)‖ + ‖J (includeDomain v)‖)
  green : ∀ v z, @inner ℝ H _ (includeTarget (M v)) (includeDomain z) =
    @inner ℝ W _ (D (includeDomain v)) (D (includeDomain z))
  regular : ∀ h f, D.adjoint (D h) = includeTarget f → ∃ v, includeDomain v = h
  stable : ∀ v, D (includeDomain v) = 0 → v = 0

/-- Density extends the Green identity and the elliptic estimate.
The same regularity input treats the kernel and lifts inhomogeneous
solutions to the strong domain. -/
theorem MetricSobolevComparison.exists_continuousLinearEquiv
    {M : N →L[ℝ] F} (data : MetricSobolevComparison M H W S) :
    ∃ B : N ≃L[ℝ] F, B.toContinuousLinearMap = M := by
  let L : H →L[ℝ] H := data.D.adjoint.comp data.D
  have adj (v z : H) : @inner ℝ H _ (L v) z = @inner ℝ W _ (data.D v) (data.D z) :=
    data.D.adjoint_inner_left z (data.D v)
  have compat (v : N) : L (data.includeDomain v) = data.includeTarget (M v) := by
    apply ext_inner_right ℝ
    intro z
    refine data.dense.induction_on z ?_ (fun a => (adj _ _).trans (data.green v a).symm)
    exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have estimate (v : H) : ‖v‖ ≤ data.C * (‖data.D v‖ + ‖data.J v‖) := by
    refine data.dense.induction_on v ?_ data.estimate
    exact isClosed_le continuous_norm
      (continuous_const.mul (data.D.continuous.norm.add data.J.continuous.norm))
  have injective : Function.Injective data.D := (injective_iff_map_eq_zero data.D).2 fun v hv => by
    have hr : data.D.adjoint (data.D v) = data.includeTarget 0 := by rw [hv,map_zero,map_zero]
    obtain ⟨z,hz⟩ := data.regular v 0 hr
    have hz0 := data.stable z (by rw [hz,hv])
    rw [← hz,hz0,map_zero]
  let form : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp L
  obtain ⟨B,hB⟩ := exists_weakMetricEquiv_of_elliptic_energy data.D data.J injective data.compact estimate
    form (fun v => (adj v v).trans (real_inner_self_eq_norm_sq _)) L (fun _ _ => rfl)
  have weak_eq (v : H) : B v = L v := congrArg (fun f : H →L[ℝ] H => f v) hB
  exact exists_strongMetricEquiv_of_weak_inverse M B data.includeDomain data.includeTarget
    data.domain_injective data.target_injective (fun v => (weak_eq _).trans (compat v))
    (fun v f h => data.regular v f ((weak_eq _).symm.trans h))

end GreenComparison

namespace StrongMetricResidual

variable {P A U F N : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

variable (model : StrongMetricResidual P A U F)

/-- Exponential coordinates for the metric coefficient in (4.11). -/
def exponentialResidual (generator : N →L[ℝ] A) (p : P × N) : F :=
  model.residual p.1 (NormedSpace.exp (generator p.2))

/-- The two blocks of the Fréchet derivative in exponential metric
coordinates. The vertical block is the computed operator in (4.11). -/
theorem exponentialResidual_derivative
    (generator : N →L[ℝ] A) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hCovariant : ContDiffAt ℝ n model.covariant10 0)
    (hDbar : ContDiffAt ℝ n model.dbar 0)
    (hCurvature : ContDiffAt ℝ n model.curvature 0)
    (hHiggs : ContDiffAt ℝ n model.higgs 0)
    (hHiggsAdjoint : ContDiffAt ℝ n model.higgsAdjoint 0)
    (covariant_one : model.covariant10 0 1 = 0)
    (left_one : ∀ u, model.leftMul 1 u = u)
    (right_one : model.rightMul (model.higgsAdjoint 0) 1 = model.higgsAdjoint 0) :
    ContDiffAt ℝ n (model.exponentialResidual generator) (0,0) ∧
    HasFDerivAt (model.exponentialResidual generator)
      ((fderiv ℝ (fun j => model.residual j 1) 0).coprod
        ((model.metricLinearization 0).comp generator)) (0,0) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hExp : ContDiffAt ℝ n (NormedSpace.exp : A → A) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) 0).contDiffAt
  have hCoord : ContDiffAt ℝ n (fun p : P × N => generator p.2) (0,0) :=
    generator.contDiff.contDiffAt.comp _ contDiff_snd.contDiffAt
  have hCoord_zero : generator ((0,0) : P × N).2 = 0 := generator.map_zero
  have hMetric := (hCoord_zero.symm ▸ hExp :
    ContDiffAt ℝ n (NormedSpace.exp : A → A) (generator ((0,0) : P × N).2)).comp ((0,0) : P × N) hCoord
  have sm : ContDiffAt ℝ n (model.exponentialResidual generator) (0,0) :=
    model.contDiffAt_residual contDiff_fst.contDiffAt hMetric
      (NormedSpace.isUnit_exp _) hCovariant hDbar hCurvature hHiggs hHiggsAdjoint
  refine ⟨sm,?_⟩
  let T := fderiv ℝ (model.exponentialResidual generator) (0,0)
  have hT : HasFDerivAt (model.exponentialResidual generator) T (0,0) :=
    (sm.differentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn)).hasFDerivAt
  let inl := ContinuousLinearMap.inl ℝ P N
  let inr := ContinuousLinearMap.inr ℝ P N
  have left : T.comp inl = fderiv ℝ (fun j => model.residual j 1) 0 := by
    have d : HasFDerivAt (fun j => model.residual j 1) (T.comp inl) 0 := by
      have dh := hT.comp (0 : P) inl.hasFDerivAt
      simpa [exponentialResidual, inl, Function.comp_def, NormedSpace.exp_zero] using dh
    exact d.fderiv.symm
  have right : T.comp inr = (model.metricLinearization 0).comp generator := by
    have fromJoint : HasFDerivAt (fun v => model.residual 0 (NormedSpace.exp (generator v)))
        (T.comp inr) 0 := by
      have dh := hT.comp (0 : N) inr.hasFDerivAt
      simpa [exponentialResidual, inr, Function.comp_def] using dh
    have hExpD : HasFDerivAt (fun v => NormedSpace.exp (generator v)) generator 0 := by
      have d := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
      have d' : HasFDerivAt (NormedSpace.exp) (1 : A →L[ℝ] A) (generator 0) := by
        simpa only [map_zero] using d
      simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using!
        d'.comp (0 : N) generator.hasFDerivAt
    have fromVertical := model.residual_hasFDerivAt_metric 0 covariant_one left_one right_one
    have h : HasFDerivAt (fun v => model.residual 0 (NormedSpace.exp (generator v)))
        ((model.metricLinearization 0).comp generator) 0 := by
      have d : HasFDerivAt (model.residual 0) (model.metricLinearization 0)
          (NormedSpace.exp (generator 0)) := by simpa [NormedSpace.exp_zero] using fromVertical
      exact d.comp (0 : N) hExpD
    exact fromJoint.unique h
  refine hT.congr_fderiv ?_
  rw [← left, ← right, ← ContinuousLinearMap.comp_coprod, ContinuousLinearMap.coprod_inl_inr,
    ContinuousLinearMap.comp_id]

variable [CompleteSpace P] [CompleteSpace N] [CompleteSpace F]

/-- The strong solution of (4.11), with its derivative and local
uniqueness in the exponential metric coordinates. The metric comparison
supplies the inverse via the weak energy equation and elliptic regularity. -/
theorem exists_exponential_metric_solution
    {H W S : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (generator : N →L[ℝ] A) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hCovariant : ContDiffAt ℝ n model.covariant10 0)
    (hDbar : ContDiffAt ℝ n model.dbar 0)
    (hCurvature : ContDiffAt ℝ n model.curvature 0)
    (hHiggs : ContDiffAt ℝ n model.higgs 0)
    (hHiggsAdjoint : ContDiffAt ℝ n model.higgsAdjoint 0)
    (covariant_one : model.covariant10 0 1 = 0)
    (left_one : ∀ u, model.leftMul 1 u = u)
    (right_one : model.rightMul (model.higgsAdjoint 0) 1 = model.higgsAdjoint 0)
    (atZero : model.residual 0 1 = 0)
    (comparison : MetricSobolevComparison ((model.metricLinearization 0).comp generator) H W S) :
    ∃ (B : N ≃L[ℝ] F) (correction : P → N),
      B.toContinuousLinearMap = (model.metricLinearization 0).comp generator ∧
      correction 0 = 0 ∧ ContDiffAt ℝ n correction 0 ∧
      HasFDerivAt correction (-(B.symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun j => model.residual j 1) 0))) 0 ∧
      (∀ᶠ j in 𝓝 (0 : P), model.exponentialResidual generator (j,correction j) = 0) ∧
      (∀ᶠ p : P × N in 𝓝 (0,0), model.exponentialResidual generator p = 0 ↔ p.2 = correction p.1) := by
  obtain ⟨B,hB⟩ := comparison.exists_continuousLinearEquiv
  obtain ⟨smooth,derivative⟩ := model.exponentialResidual_derivative generator hn
    hCovariant hDbar hCurvature hHiggs hHiggsAdjoint covariant_one left_one right_one
  obtain ⟨correction,h0,hs,hd,solved,unique⟩ :=
    exists_implicit_parameter_graph_with_uniqueness hn (model.exponentialResidual generator)
      (by simpa [exponentialResidual, NormedSpace.exp_zero] using atZero) smooth
      (fderiv ℝ (fun j => model.residual j 1) 0) B (by rw [hB]; exact derivative)
  exact ⟨B,correction,hB,h0,hs,hd,solved,unique⟩

omit [CompleteSpace P] in
/-- Use the strong exponential equation as a local chart for reductions
in the original topology. Only the coordinate interpretation of
its zero set and the Sobolev comparison are needed in addition to the
coefficient data of (4.11). -/
theorem exists_reductionEquationAt_of_exponentialResidual
    {X R H W S : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    {solves : X → R → Prop} {x : X}
    (encode : X → P) (encode_zero : encode x = 0) (encode_continuous : ContinuousAt encode x)
    (decode : N → R) (decode_continuous : ContinuousAt decode 0)
    (generator : N →L[ℝ] A)
    (hCovariant : ContDiffAt ℝ 1 model.covariant10 0)
    (hDbar : ContDiffAt ℝ 1 model.dbar 0)
    (hCurvature : ContDiffAt ℝ 1 model.curvature 0)
    (hHiggs : ContDiffAt ℝ 1 model.higgs 0)
    (hHiggsAdjoint : ContDiffAt ℝ 1 model.higgsAdjoint 0)
    (covariant_one : model.covariant10 0 1 = 0)
    (left_one : ∀ u, model.leftMul 1 u = u)
    (right_one : model.rightMul (model.higgsAdjoint 0) 1 = model.higgsAdjoint 0)
    (atZero : model.residual 0 1 = 0)
    (comparison : MetricSobolevComparison ((model.metricLinearization 0).comp generator) H W S)
    (sound : ∀ᶠ p : X × N in 𝓝 (x,0),
      model.exponentialResidual generator (encode p.1,p.2) = 0 → solves p.1 (decode p.2)) :
    ∃ eqn : ReductionEquationAt solves x P N,
      ∃ B : N ≃L[ℝ] N, B.toContinuousLinearMap = eqn.M := by
  obtain ⟨B,hB⟩ := comparison.exists_continuousLinearEquiv
  obtain ⟨smooth,derivative⟩ := model.exponentialResidual_derivative generator le_rfl
    hCovariant hDbar hCurvature hHiggs hHiggsAdjoint covariant_one left_one right_one
  let eqn := ReductionEquationAt.ofBanachEquation encode encode_zero encode_continuous decode
    decode_continuous (model.exponentialResidual generator)
    (by simpa [exponentialResidual, NormedSpace.exp_zero] using atZero) sound smooth
    (fderiv ℝ (fun j => model.residual j 1) 0) B (by rw [hB]; exact derivative)
  exact ⟨eqn,ContinuousLinearEquiv.refl ℝ N,rfl⟩

omit [CompleteSpace P] [CompleteSpace N] [CompleteSpace F] in
/-- If the residual with the reference metric held fixed has zero
variation along a path, the metric furnished by the implicit graph
is stationary along that path. -/
theorem exponentialMetric_hasDerivAt_zero_of_fixed_residual
    (generator : N →L[ℝ] A) (B : N ≃L[ℝ] F) (horizontal : P →L[ℝ] F)
    (joint : HasFDerivAt (model.exponentialResidual generator)
      (horizontal.coprod B.toContinuousLinearMap) (0,0))
    {correction : P → N} (correction_zero : correction 0 = 0)
    (correction_derivative : HasFDerivAt correction (-(B.symm.toContinuousLinearMap.comp horizontal)) 0)
    {p : ℝ → P} {v : P} (p_zero : p 0 = 0) (p_derivative : HasDerivAt p v 0)
    (fixed_derivative : HasDerivAt (fun t => model.residual (p t) 1) 0 0) :
    HasDerivAt (fun t => NormedSpace.exp (generator (correction (p t)))) 0 0 := by
  have pair : HasDerivAt (fun t => (p t, (0 : N))) (v,0) 0 := by
    simpa using p_derivative.prodMk (hasDerivAt_const (0 : ℝ) (0 : N))
  have hFixed : HasDerivAt (fun t => model.residual (p t) 1) (horizontal v) 0 := by
    have h := joint.comp_hasDerivAt_of_eq 0 pair (by simp [p_zero])
    simpa [exponentialResidual, NormedSpace.exp_zero, Function.comp_def] using h
  have horizontal_zero := hFixed.unique fixed_derivative
  have hCor : HasDerivAt (fun t => correction (p t)) 0 0 := by
    have h := correction_derivative.comp_hasDerivAt_of_eq 0 p_derivative p_zero.symm
    simpa [horizontal_zero, Function.comp_def] using h
  have hGenerator : HasDerivAt (fun t => generator (correction (p t))) 0 0 := by
    simpa [Function.comp_def] using generator.hasFDerivAt.comp_hasDerivAt 0 hCor
  have hExp := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
  have h := hExp.comp_hasDerivAt_of_eq 0 hGenerator (by rw [p_zero,correction_zero,map_zero])
  simpa [Function.comp_def] using h

omit [CompleteSpace P] [CompleteSpace N] [CompleteSpace F] in
/-- A semiharmonic path makes the fixed-metric residual stationary.
The implicit solution therefore has zero metric variation, as used
in CTW Theorem 4.24. The residual comparison is stated in the
actual target norm of the chosen metric coordinates. -/
theorem exponentialMetric_hasDerivAt_zero_of_semiharmonic
    {E V T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedSpace ℝ T] [IsScalarTower ℝ ℂ T]
    (generator : N →L[ℝ] A) (B : N ≃L[ℝ] F) (horizontal : P →L[ℝ] F)
    (joint : HasFDerivAt (model.exponentialResidual generator)
      (horizontal.coprod B.toContinuousLinearMap) (0,0))
    {correction : P → N} (correction_zero : correction 0 = 0)
    (correction_derivative : HasFDerivAt correction (-(B.symm.toContinuousLinearMap.comp horizontal)) 0)
    {p : ℝ → P} {v : P} (p_zero : p 0 = 0) (p_derivative : HasDerivAt p v 0)
    (L : HitchinMetric.Linearization E V T) (compare : T →L[ℝ] F) (baseCurvature : T)
    (a φ : ℝ → V) (b ψ χ : V) (ha0 : a 0 = 0) (hφ0 : φ 0 = L.higgs)
    (ha : HasDerivAt a (b + L.tau b) 0) (hφ : HasDerivAt φ (ψ + χ) 0)
    (typeLeft : L.bracket χ (L.tau L.higgs) = 0)
    (typeRight : L.bracket L.higgs (L.tau χ) = 0)
    (semiharmonic : L.covariant b = (1 / 4 : ℂ) • L.bracket (L.tau L.higgs) ψ)
    (sameResidual : ∀ᶠ t : ℝ in 𝓝 0, model.residual (p t) 1 =
      compare (L.residual baseCurvature (a t) (φ t) L.tau)) :
    HasDerivAt (fun t => NormedSpace.exp (generator (correction (p t)))) 0 0 := by
  have d := L.residual_hasDerivAt baseCurvature a φ (fun _ => L.tau) b ψ χ 0
    ha0 hφ0 rfl (by simpa using ha) hφ (by simpa using hasDerivAt_const (0 : ℝ) L.tau)
    typeLeft typeRight semiharmonic
  have hz : HasDerivAt (fun t => compare (L.residual baseCurvature (a t) (φ t) L.tau)) 0 0 := by
    simpa [Function.comp_def] using compare.hasFDerivAt.comp_hasDerivAt 0 d
  exact model.exponentialMetric_hasDerivAt_zero_of_fixed_residual generator B horizontal joint
    correction_zero correction_derivative p_zero p_derivative (hz.congr_of_eventuallyEq sameResidual)

end StrongMetricResidual

end NonlinearHodge.PaperGeometry.HitchinSlice
