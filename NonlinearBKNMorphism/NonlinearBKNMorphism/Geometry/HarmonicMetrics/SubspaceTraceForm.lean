import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HermitianSubspaceWeight
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixReductionForm
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
open Filter Matrix
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} {H R : E → HMat n} {x : E}

local instance projectionTopology {k : ℕ} : TopologicalSpace (HMat k) :=
  (inferInstance : NormedAddCommGroup (HMat k)).toUniformSpace.toTopologicalSpace
local instance projectionModule {k : ℕ} : Module ℝ (HMat k) :=
  (inferInstance : NormedSpace ℝ (HMat k)).toModule

private def compression (C : Matrix (Fin n) (Fin r) ℂ) : HMat n →L[ℝ] HMat r :=
  (show HMat n →ₗ[ℝ] HMat r from
    { toFun := fun A => Cᴴ * A * C
      map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul];rfl }).toContinuousLinearMap

private def inflateBlock (C : Matrix (Fin n) (Fin r) ℂ) : HMat r →L[ℝ] HMat n :=
  (show HMat r →ₗ[ℝ] HMat n from
    { toFun := fun A => C * A * Cᴴ
      map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul];rfl }).toContinuousLinearMap

def realTrace (n : ℕ) : HMat n →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap

private theorem inverse_smooth (hH : ContDiffAt ℝ ∞ H x) (h : (H x).PosDef) :
    ContDiffAt ℝ ∞ (fun y => (H y)⁻¹) x := by
  obtain ⟨a,ha⟩ := h.isUnit
  have hA : AnalyticAt ℝ (Inv.inv : HMat n → HMat n) (H x) := by
    rw [show (Inv.inv : HMat n → HMat n) = Ring.inverse from
      funext Matrix.nonsing_inv_eq_ringInverse,← ha]
    exact analyticAt_inverse (𝕜 := ℝ) a
  exact hA.contDiffAt.comp x hH

private theorem prod_derivative {A B : E → HMat n} (ha : DifferentiableAt ℝ A x)
    (hb : DifferentiableAt ℝ B x) (v : E) :
    fderiv ℝ (fun y => A y * B y) x v =
      A x * fderiv ℝ B x v + fderiv ℝ A x v * B x := by
  rw [fderiv_fun_mul' ha hb]
  rfl

private theorem inv_derivative (hH : ContDiffAt ℝ ∞ H x)
    (hpos : ∀ᶠ y in 𝓝 x, (H y).PosDef) (v : E) :
    fderiv ℝ (fun y => (H y)⁻¹) x v = -((H x)⁻¹ * fderiv ℝ H x v * (H x)⁻¹) := by
  have hr := (inverse_smooth hH hpos.self_of_nhds).differentiableAt (by simp)
  have he : (fun y => (H y)⁻¹ * H y) =ᶠ[𝓝 x] fun _ => 1 :=
    hpos.mono fun y hy =>
      Matrix.nonsing_inv_mul _ ((H y).isUnit_iff_isUnit_det.mp hy.isUnit)
  have hi := mul_eq_one_comm.mp he.self_of_nhds
  have hp : (H x)⁻¹ * fderiv ℝ H x v + fderiv ℝ (fun y => (H y)⁻¹) x v * H x = 0 := by
    rw [← prod_derivative hr (hH.differentiableAt (by simp)),he.fderiv_eq (𝕜:=ℝ),
      (hasFDerivAt_const _ x (𝕜:=ℝ)).fderiv]
    rfl
  have hd := congrArg (fun A : HMat n => A * (H x)⁻¹) (eq_neg_of_add_eq_zero_right hp)
  simp only [mul_assoc,hi,mul_one,neg_mul] at hd
  rw [mul_assoc,hd]

/-- The logarithmic derivative of the induced determinant metric
of the invariant subspace, written in a flat frame. -/
def subspaceTraceForm (H R : E → HMat n) (C : Matrix (Fin n) (Fin r) ℂ) (x : E) :
    E →L[ℝ] ℝ :=
  (realTrace n).comp ((ContinuousLinearMap.mul ℝ (HMat n) (subProjection (H x) C)).comp
    (reductionForm H R x))

@[simp] theorem subspaceTraceForm_apply (H R : E → HMat n)
    (C : Matrix (Fin n) (Fin r) ℂ) (x v : E) :
    subspaceTraceForm H R C x v = (subProjection (H x) C * reductionForm H R x v).trace.re := rfl

theorem subspaceTraceForm_frame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {A T : F → HMat n} {C : Matrix (Fin n) (Fin r) ℂ}
    (du : DifferentiableAt ℝ u x) (hA : DifferentiableAt ℝ A (u x))
    (hAT : A (u x) * T (u x) = 1) (h : H x * R x = 1)
    (U V : HMat n) (hU : U * V = 1)
    (he : ∀ᶠ y in 𝓝 x, H y = Uᴴ * A (u y) * U)
    {L : HMat r} (hc : U * C = C * L) (hl : IsUnit L) :
    subspaceTraceForm H R C x = (subspaceTraceForm A T C (u x)).comp (fderiv ℝ u x) := by
  ext1 v
  rw [ContinuousLinearMap.comp_apply,subspaceTraceForm_apply,subspaceTraceForm_apply,
    subProjection_covariant he.self_of_nhds (mul_eq_one_comm.mp hU) hc hl,
    reductionForm_frame du hA hAT h U V hU he]
  rw [← mul_assoc,← mul_assoc,mul_assoc _ U V,hU,mul_one,
    Matrix.trace_mul_comm _ U,← mul_assoc,← mul_assoc,hU,one_mul]

variable {C : Matrix (Fin n) (Fin r) ℂ}

theorem subProjection_smooth (hC : Function.Injective C.mulVec)
    (hH : ContDiffAt ℝ ∞ H x) (hpos : (H x).PosDef) :
    ContDiffAt ℝ ∞ (fun y => subProjection (H y) C) x := by
  have hG := (compression C).contDiff.contDiffAt.comp x hH
  exact ((inflateBlock C).contDiff.contDiffAt.comp x
    (inverse_smooth hG (subGram_posDef hC hpos))).mul hH

private theorem d_block {k : ℕ} (L : HMat n →L[ℝ] HMat k)
    (hH : DifferentiableAt ℝ H x) (v : E) :
    fderiv ℝ (fun y => L (H y)) x v = L (fderiv ℝ H x v) := by
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x hH.hasFDerivAt).fderiv v

/-- Only the off-diagonal block of the logarithmic derivative of H
moves the H-orthogonal projection onto a fixed flat subspace. -/
theorem subProjection_derivative (hC : Function.Injective C.mulVec)
    (hH : ContDiffAt ℝ ∞ H x) (hpos : ∀ᶠ y in 𝓝 x, (H y).PosDef)
    (hR : H x * R x = 1) (v : E) :
    let P := subProjection (H x) C
    fderiv ℝ (fun y => subProjection (H y) C) x v =
      P * reductionForm H R x v * (1 - P) := by
  let Q := fun y => compression C (H y)
  let V := fun y => (Q y)⁻¹
  let D := fun y => inflateBlock C (V y)
  have hQ : ContDiffAt ℝ ∞ Q x := (compression C).contDiff.contDiffAt.comp x hH
  have hp : ∀ᶠ y in 𝓝 x, (Q y).PosDef :=
    hpos.mono fun _ hy => subGram_posDef hC hy
  have hV : ContDiffAt ℝ ∞ V x := inverse_smooth hQ hp.self_of_nhds
  have hD : ContDiffAt ℝ ∞ D x := (inflateBlock C).contDiff.contDiffAt.comp x hV
  have dD : fderiv ℝ D x v = -(D x * fderiv ℝ H x v * D x) := by
    have hq : fderiv ℝ Q x v = compression C (fderiv ℝ H x v) :=
      d_block _ (hH.differentiableAt (by simp)) _
    have hv : fderiv ℝ V x v = -(V x * fderiv ℝ Q x v * V x) :=
      inv_derivative hQ hp v
    have de : fderiv ℝ D x v = inflateBlock C (fderiv ℝ V x v) :=
      d_block _ (hV.differentiableAt (by simp)) _
    rw [de,hv,hq,map_neg]
    change -(C * (V x * (Cᴴ * fderiv ℝ H x v * C) * V x) * Cᴴ) =
      -(C * V x * Cᴴ * fderiv ℝ H x v * (C * V x * Cᴴ))
    simp only [Matrix.mul_assoc]
  have eq : H x * reductionForm H R x v = fderiv ℝ H x v := by
    rw [reductionForm_apply,← mul_assoc,hR,one_mul]
  change fderiv ℝ (fun y => D y * H y) x v = D x * H x * _ * (1 - D x * H x)
  rw [prod_derivative (hD.differentiableAt (by simp)) (hH.differentiableAt (by simp)),
    dD,neg_mul,← sub_eq_add_neg,mul_sub,mul_one,mul_assoc (D x) (H x),eq]
  simp only [mul_assoc]

theorem subspaceTraceForm_smooth (hC : Function.Injective C.mulVec)
    (hH : ContDiffAt ℝ ∞ H x) (hR : ContDiffAt ℝ ∞ R x) (hp : (H x).PosDef) :
    ContDiffAt ℝ ∞ (subspaceTraceForm H R C) x := by
  have hP := subProjection_smooth hC hH hp
  have hd := ((ContinuousLinearMap.mul ℝ (HMat n)).contDiff.contDiffAt.comp x hP).clm_comp
    (reductionForm_smooth hH hR)
  exact (show ContDiffAt ℝ ∞ (fun _ : E => realTrace n) x from contDiffAt_const).clm_comp hd

private theorem d_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E → E →L[ℝ] F} (ha : DifferentiableAt ℝ A x) (v w : E) :
    fderiv ℝ (fun y => A y v) x w = fderiv ℝ A x w v := by
  have h := ha.hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜:=ℝ))
  rw [h.fderiv]
  simp

theorem subspaceTraceForm_derivative (hC : Function.Injective C.mulVec)
    (hH : ContDiffAt ℝ ∞ H x) (hR : ContDiffAt ℝ ∞ R x)
    (hp : ∀ᶠ y in 𝓝 x, (H y).PosDef) (hi : H x * R x = 1) (u v : E) :
    let P := subProjection (H x) C
    let B := reductionForm H R
    fderiv ℝ (subspaceTraceForm H R C) x u v =
      realTrace n (P * fderiv ℝ B x u v) +
        realTrace n (P * B x u * (1 - P) * B x v) := by
  let P := fun y => subProjection (H y) C
  let B := reductionForm H R
  have hP : DifferentiableAt ℝ P x :=
    (subProjection_smooth hC hH hp.self_of_nhds).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B x := reductionForm_differentiableAt hH hR
  have hBv : DifferentiableAt ℝ (fun y => B y v) x :=
    hB.clm_apply (differentiableAt_const v)
  have he := (subspaceTraceForm_smooth hC hH hR hp.self_of_nhds).differentiableAt (by simp)
  have hdv : DifferentiableAt ℝ (fun y => P y * B y v) x := hP.mul hBv
  have h := (realTrace n).hasFDerivAt.comp x hdv.hasFDerivAt
  have hd : fderiv ℝ P x u = P x * B x u * (1 - P x) :=
    subProjection_derivative hC hH hp hi u
  dsimp only
  rw [← d_eval he]
  change fderiv ℝ (realTrace n ∘ (fun y => P y * B y v)) x u = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply,prod_derivative hP hBv,
    d_eval hB,hd,map_add]

/-- Harmonicity cancels the derivative of the connection coefficient.
Only the trace square of the off-diagonal block remains. -/
theorem subspaceTraceForm_divergence (hC : Function.Injective C.mulVec)
    (hH : ContDiffAt ℝ ∞ H x) (hR : ContDiffAt ℝ ∞ R x)
    (hp : ∀ᶠ y in 𝓝 x, (H y).PosDef) (hi : H x * R x = 1)
    {ι : Type*} [Fintype ι] (e : ι → E) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hh : (∑ i, (fderiv ℝ (reductionForm H R) x (e i) (e i) -
      reductionForm H R x (Γ (e i) (e i)))) = 0) :
    let P := subProjection (H x) C
    let B := reductionForm H R
    (∑ i, (fderiv ℝ (subspaceTraceForm H R C) x (e i) (e i) -
      subspaceTraceForm H R C x (Γ (e i) (e i)))) =
    ∑ i, (P * B x (e i) * (1 - P) * B x (e i)).trace.re := by
  let P := subProjection (H x) C
  let B := reductionForm H R
  have h (u : E) :
      fderiv ℝ (subspaceTraceForm H R C) x u u - subspaceTraceForm H R C x (Γ u u) =
        realTrace n (P * (fderiv ℝ B x u u - B x (Γ u u))) +
        realTrace n (P * B x u * (1 - P) * B x u) := by
    rw [subspaceTraceForm_derivative hC hH hR hp hi,mul_sub P,map_sub,add_sub_right_comm]
    rfl
  simp_rw [h]
  rw [Finset.sum_add_distrib,← map_sum,← Finset.mul_sum]
  change realTrace n (P * (∑ i, (fderiv ℝ (reductionForm H R) x (e i) (e i) -
      reductionForm H R x (Γ (e i) (e i))))) + _ = _
  rw [hh,mul_zero,map_zero,zero_add]
  rfl

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
