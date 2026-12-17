import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinMetricLinearization
import ComplexFiberBundle.Analysis.Elliptic.HitchinReductionImplicit
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Weak invertibility of the linearized Hitchin reduction equation -/

noncomputable section

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {X R P N E U F : Type*}
  [TopologicalSpace X] [TopologicalSpace R]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

variable {solves : X → R → Prop} {x : X}
  (eqn : ReductionEquationAt solves x P N)
  (L : HitchinMetric.Linearization E U F)

omit [CompleteSpace N] in
/-- Along a metric variation the Higgs field is fixed. Identifying the
coordinate residual with the negative Riesz representative of the curvature
residual determines the whole vertical Fréchet derivative. -/
theorem ReductionEquationAt.metricDerivative_eq_of_hitchinPaths
    (generator : N → E) (riesz : F →L[ℝ] N) (baseCurvature : F)
    (paths : ∀ v : N, ∃ (a : ℝ → U) (τ : ℝ → U →L[ℝ] U),
      a 0 = 0 ∧ τ 0 = L.tau ∧
      HasDerivAt a (-(L.partialA (generator v))) 0 ∧
      HasDerivAt τ (((L.action (generator v)).restrictScalars ℝ).comp L.tau) 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, eqn.residual (0,t • v) =
        -riesz (L.residual baseCurvature (a t) L.higgs (τ t)))) :
    ∀ v, eqn.M v = riesz (L.Ddoubleprime (L.Dprime (generator v))) := by
  intro v
  obtain ⟨a,τ,ha0,hτ0,ha,hτ,chart⟩ := paths v
  have ar : HasDerivAt (fun t : ℝ => ((0 : P), t • v)) (0,v) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (0 : P)).prodMk ((hasDerivAt_id 0).smul_const v)
  have dh : HasDerivAt (fun t : ℝ => eqn.residual (0,t • v)) (eqn.M v) 0 := by
    have h := eqn.derivative.comp_hasDerivAt_of_eq 0 ar (by simp)
    simpa using! h
  have dr := L.residual_hasDerivAt baseCurvature a (fun _ => L.higgs) τ
    0 0 0 (generator v) ha0 rfl hτ0 (by simpa using ha)
    (by simpa using hasDerivAt_const (0 : ℝ) L.higgs) hτ
    (by simp) (by simp) (by simp)
  have h : HasDerivAt (fun t => -riesz (L.residual baseCurvature (a t) L.higgs (τ t)))
      (riesz (L.Ddoubleprime (L.Dprime (generator v)))) 0 := by
    simpa only [map_neg, neg_neg, Function.comp_apply] using!
      (riesz.hasFDerivAt.comp_hasDerivAt 0 dr).neg
  exact dh.unique (h.congr_of_eventuallyEq chart)

omit [IsScalarTower ℝ ℂ U] [IsScalarTower ℝ ℂ F] in
/-- In the weak formulation, the Green identity for the first-order
operator gives the positive diagonal of the signed metric derivative.
The local chart may use a stronger norm than the one-form energy norm. -/
theorem ReductionEquationAt.exists_metricEquiv_of_green
    {W S : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (stable : L.StabilityData)
    (generator : N → E) (generator_injective : Function.Injective generator)
    (riesz : F →L[ℝ] N)
    (test : ∀ v f, @inner ℝ N _ (riesz f) v = stable.twoFormTest (generator v) f)
    (vertical : ∀ v, eqn.M v = riesz (L.Ddoubleprime (L.Dprime (generator v))))
    (D : N →L[ℝ] W) (J : N →L[ℝ] S) (compact : IsCompactOperator J) {C : NNReal}
    (estimate : ∀ z, ‖z‖ ≤ C * (‖D z‖ + ‖J z‖))
    (oneFormNorm : ∀ z, stable.oneFormPairing (L.Dprime (generator z))
        (L.Dprime (generator z)) = ‖D z‖ ^ 2) :
    ∃ B : N ≃L[ℝ] N, B.toContinuousLinearMap = eqn.M := by
  have diagonal (z : N) : @inner ℝ N _ (eqn.M z) z = ‖D z‖ ^ 2 := by
    rw [vertical, test, stable.green, oneFormNorm]
  have kernel (z : N) (hz : D z = 0) : z = 0 := by
    have h := oneFormNorm z
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    apply generator_injective
    apply stable.stable
    exact (stable.positive _ h).trans (by
      have h0 := oneFormNorm 0
      rw [map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h0
      exact (stable.positive _ h0).symm)
  have injective : Function.Injective D := (injective_iff_map_eq_zero D).2 kernel
  let form : N →L[ℝ] N →L[ℝ] ℝ := (innerSL ℝ : N →L[ℝ] N →L[ℝ] ℝ).comp eqn.M
  exact exists_weakMetricEquiv_of_elliptic_energy D J injective compact estimate
    form diagonal eqn.M (fun _ _ => rfl)

/-- Green's identity and the elliptic estimate need only be shown on the
dense smooth core of the metric space. Kernel regularity lets stability on
that core imply injectivity on the completion. -/
theorem ReductionEquationAt.exists_metricEquiv_of_smooth_core
    {A W S : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (smoothSection : A → N) (dense : DenseRange smoothSection)
    (D : N →L[ℝ] W) (J : N →L[ℝ] S) (compact : IsCompactOperator J) {C : NNReal}
    (energy : ∀ a, @inner ℝ N _ (eqn.M (smoothSection a)) (smoothSection a) =
      ‖D (smoothSection a)‖ ^ 2)
    (estimate : ∀ a, ‖smoothSection a‖ ≤ C * (‖D (smoothSection a)‖ + ‖J (smoothSection a)‖))
    (kernel_regular : ∀ z, D z = 0 → ∃ a, smoothSection a = z)
    (stable : ∀ a, D (smoothSection a) = 0 → smoothSection a = 0) :
    ∃ B : N ≃L[ℝ] N, B.toContinuousLinearMap = eqn.M := by
  have diagonal (z : N) : @inner ℝ N _ (eqn.M z) z = ‖D z‖ ^ 2 := by
    refine dense.induction_on z ?_ energy
    exact isClosed_eq (eqn.M.continuous.inner continuous_id) (D.continuous.norm.pow 2)
  have elliptic (z : N) : ‖z‖ ≤ C * (‖D z‖ + ‖J z‖) := by
    refine dense.induction_on z ?_ estimate
    exact isClosed_le continuous_norm (continuous_const.mul (D.continuous.norm.add J.continuous.norm))
  have injective : Function.Injective D := (injective_iff_map_eq_zero D).2 fun z hz => by
    obtain ⟨a,rfl⟩ := kernel_regular z hz
    exact stable a hz
  let form : N →L[ℝ] N →L[ℝ] ℝ := (innerSL ℝ : N →L[ℝ] N →L[ℝ] ℝ).comp eqn.M
  exact exists_weakMetricEquiv_of_elliptic_energy D J injective compact elliptic
    form diagonal eqn.M (fun _ _ => rfl)

end NonlinearHodge.PaperGeometry.HitchinSlice
