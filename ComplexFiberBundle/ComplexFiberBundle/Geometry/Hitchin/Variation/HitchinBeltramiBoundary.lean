import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinThetaCocycle
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion
import Mathlib.Analysis.Calculus.VectorField

/-! # Exact Beltrami differentials and Dolbeault boundaries -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open Filter
open scoped Topology

/-- The Lie derivative of the constant complex structure in a
holomorphic curve chart. The use of constant extensions of the
evaluation vector gives the coefficient of the tensor at the point. -/
theorem lieDerivative_complexStructure_eq_dbar (v : ℂ → ℂ) (z w : ℂ) :
    VectorField.lieBracket ℝ v (fun _ => Complex.I * w) z -
      Complex.I * VectorField.lieBracket ℝ v (fun _ => w) z =
      (2 * Complex.I) • LocalDolbeault.dbar v z w := by
  simp only [VectorField.lieBracket, fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_sub,
    LocalDolbeault.dbar, LocalDolbeault.antiPart_apply, smul_eq_mul]
  rw [← mul_assoc, show (2 * Complex.I : ℂ) * 2⁻¹ = Complex.I by ring]
  ring_nf
  rw [pow_two, Complex.I_mul_I]
  ring

variable {H K Z F V M A ι : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}

/-- The chart interpretation of the Higgs and Dolbeault coefficients
used in CTW Remark 4.11. Each coordinate function is only used on the
open chart or through its germ there. The two evaluating families
detect equality of the global one-form coefficients. -/
structure HolomorphicContractionFrames
    (D : GaugeDeformationComplex (Z := Z) (F := F) adj) (V M A ι : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] where
  domain : ι → Set ℂ
  open_domain : ∀ i, IsOpen (domain i)
  higgs : ι → ℂ → ℂ →L[ℂ] A
  holomorphic : ∀ i (z : domain i), DifferentiableAt ℂ (higgs i) z.val
  bracket : A →ₗ[ℂ] A →ₗ[ℂ] A
  bracket_self : ∀ a, bracket a a = 0
  vector : V → ι → ℂ → ℂ
  vector_diff : ∀ v i (z : domain i), DifferentiableAt ℝ (vector v i) z.val
  beltrami : M →ₗ[ℂ] (∀ i, domain i → ℂ → ℂ)
  gaugeSection : Z →ₗ[ℂ] (ι → ℂ → A)
  connectionValue : H →ₗ[ℂ] (∀ i, domain i → ℂ → A)
  higgsValue : K →ₗ[ℂ] (∀ i, domain i → ℂ → A)
  connection_faithful : Function.Injective connectionValue
  higgs_faithful : Function.Injective higgsValue
  curveGauge : V →ₗ[ℂ] M
  vectorHiggs : V →ₗ[ℂ] Z
  contraction : M →ₗ[ℂ] H
  gauge_curve : ∀ v i (z : domain i) w,
    beltrami (curveGauge v) i z w =
      VectorField.lieBracket ℝ (vector v i) (fun _ => Complex.I * w) z.val -
        Complex.I * VectorField.lieBracket ℝ (vector v i) (fun _ => w) z.val
  section_contraction : ∀ v i (z : domain i),
    gaugeSection (vectorHiggs v) i z.val = higgs i z.val (vector v i z.val)
  connection_contraction : ∀ μ i (z : domain i) w,
    connectionValue (contraction μ) i z w =
      (1 / (2 * Complex.I)) • higgs i z.val (beltrami μ i z w)
  gauge_dbar : ∀ a i (z : domain i) w,
    connectionValue (D.doubleZero a).1 i z w = LocalDolbeault.dbar (gaugeSection a i) z.val w
  gauge_bracket : ∀ a i (z : domain i) w,
    higgsValue (D.doubleZero a).2 i z w =
      bracket ((1 / (2 * Complex.I)) • higgs i z.val w) (gaugeSection a i z.val)

namespace HolomorphicContractionFrames

variable {D : GaugeDeformationComplex (Z := Z) (F := F) adj}
  (C : HolomorphicContractionFrames D V M A ι)

/-- Any two Higgs values in a curve chart are scalar multiples of the
value at 1. Their alternating bracket vanishes. -/
theorem bracket_higgs (i : ι) (z u v c d : ℂ) :
    C.bracket (c • C.higgs i z u) (d • C.higgs i z v) = 0 := by
  have h (q : ℂ) : C.higgs i z q = q • C.higgs i z 1 := by
    simpa using (C.higgs i z).map_smul q (1 : ℂ)
  rw [h u, h v]
  simp only [map_smul, LinearMap.smul_apply, C.bracket_self, smul_zero]

/-- In the holomorphic adjoint frame, differentiating the gauge
section Φ(v) differentiates only the coefficient of v. -/
theorem dbar_vectorHiggs (v : V) (i : ι) (z : C.domain i) (w : ℂ) :
    LocalDolbeault.dbar (C.gaugeSection (C.vectorHiggs v) i) z.val w =
      C.higgs i z.val (LocalDolbeault.dbar (C.vector v i) z.val w) := by
  have germ : C.gaugeSection (C.vectorHiggs v) i =ᶠ[𝓝 z.val]
      fun y => C.higgs i y (C.vector v i y) := by
    filter_upwards [(C.open_domain i).mem_nhds z.property] with y hy
    exact C.section_contraction v i ⟨y,hy⟩
  rw [LocalDolbeault.dbar_congr_germ germ]
  exact LocalDolbeault.dbar_frame (C.holomorphic i z) (C.vector_diff v i z) w

/-- CTW Remark 4.11. Compare the derivative and bracket components of
the infinitesimal gauge equation in the holomorphic frames. -/
theorem contraction_curveGauge (v : V) :
    (C.contraction (C.curveGauge v), 0) = D.doubleZero (C.vectorHiggs v) := by
  apply Prod.ext
  · apply C.connection_faithful
    funext i z w
    change C.connectionValue (C.contraction (C.curveGauge v)) i z w = _
    rw [C.connection_contraction, C.gauge_curve, lieDerivative_complexStructure_eq_dbar, map_smul,
      smul_smul, C.gauge_dbar, C.dbar_vectorHiggs]
    have h : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    rw [div_mul_cancel₀ _ h, one_smul]
  · apply C.higgs_faithful
    funext i z w
    change C.higgsValue 0 i z w = _
    rw [map_zero, C.gauge_bracket, C.section_contraction]
    simpa only [one_smul, Pi.zero_apply] using (C.bracket_higgs i z.val w (C.vector v i z.val) (1 / (2 * Complex.I)) 1).symm

/-- The coordinate identities and local product rule provide the
contraction identity of the joint complex. -/
def toJointDeformation : JointDeformation D V M where
  curveGauge := C.curveGauge
  vectorHiggs := C.vectorHiggs
  beltramiHiggs := C.contraction.prod 0
  contraction := C.contraction_curveGauge

/-- A vector in the kernel of the curve operator is holomorphic by the
local Cauchy–Riemann condition. -/
theorem kernel_curveGauge_holomorphic {v : V} (hv : C.curveGauge v = 0)
    (i : ι) (z : C.domain i) : DifferentiableAt ℂ (C.vector v i) z.val := by
  apply LocalDolbeault.differentiableAt_of_dbar_eq_zero (C.vector_diff v i z)
  apply ContinuousLinearMap.ext
  intro w
  have h := C.gauge_curve v i z w
  rw [hv, map_zero, lieDerivative_complexStructure_eq_dbar] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

theorem curveGauge_injective_of_noHolomorphicVectorFields
    (vanishing : ∀ v, (∀ i (z : C.domain i), DifferentiableAt ℂ (C.vector v i) z.val) → v = 0) :
    Function.Injective C.curveGauge := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  exact fun v hv => vanishing v (C.kernel_curveGauge_holomorphic hv)

/-- CTW Lemma 4.13 in the holomorphic frames. The global vanishing of
holomorphic vector fields and the Serre-duality isomorphism are the
inputs for the degree-zero and degree-two vanishing. -/
theorem cohomology_exact_of_holomorphic_frames
    (vanishing : ∀ v, (∀ i (z : C.domain i), DifferentiableAt ℂ (C.vector v i) z.val) → v = 0)
    (duality : (F ⧸ LinearMap.range D.doubleOne) ≃ₗ[ℂ] (LinearMap.ker D.doubleZero →ₗ[ℂ] ℂ)) :
    Function.Injective C.toJointDeformation.gauge ∧
      Function.Surjective C.toJointDeformation.residual ∧
      Function.Injective C.toJointDeformation.includeH1 ∧
      LinearMap.range C.toJointDeformation.includeH1 = LinearMap.ker C.toJointDeformation.projectH1 ∧
      Function.Surjective C.toJointDeformation.projectH1 :=
  C.toJointDeformation.cohomology_exact_of_serre_duality
    (C.curveGauge_injective_of_noHolomorphicVectorFields vanishing) duality

section Residual

variable
  (residualValue : F →ₗ[ℂ] (∀ i, C.domain i → ℂ → ℂ → A))
  (residual_faithful : Function.Injective residualValue)
  (residual_connection : ∀ β i (z : C.domain i) u w,
    residualValue (D.doubleOne (β, 0)) i z u w =
      C.bracket ((1 / (2 * Complex.I)) • C.higgs i z.val u) (C.connectionValue β i z w))

include residual_faithful residual_connection in
/-- The same chart model proves closedness for every Beltrami
differential, using the mixed bracket in CTW Lemma 4.9. -/
theorem contraction_closed (μ : M) : D.doubleOne (C.toJointDeformation.beltramiHiggs μ) = 0 := by
  change D.doubleOne (C.contraction μ, 0) = 0
  apply residual_faithful
  rw [map_zero]
  funext i z u w
  rw [residual_connection, C.connection_contraction]
  exact C.bracket_higgs i z.val u (C.beltrami μ i z w) (1 / (2 * Complex.I)) (1 / (2 * Complex.I))

/-- The Higgs field on deformation cohomology obtained from the
holomorphic chart formulas. -/
def thetaOnCurveH1 : C.toJointDeformation.CurveH1 →ₗ[ℂ] JointDeformation.FixedH1 D :=
  C.toJointDeformation.thetaOnCurveH1
    (C.contraction_closed residualValue residual_faithful residual_connection)

end Residual

end HolomorphicContractionFrames

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
