import Mathlib.Analysis.Matrix.Normed
import ComplexFiberBundle.Geometry.HodgeVariation.UnitaryGramDerivative

noncomputable section
open Filter Complex
open scoped ComplexConjugate Topology InnerProductSpace ContDiff Matrix
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped Matrix.Norms.Operator
variable {n : ℕ}
local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ

def detRow : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin n → ℂ) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    have h : Continuous (fun f : Fin n → Fin n → ℂ => Matrix.of f) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact h.matrix_det

def rows : 𝕄 →L[ℂ] (Fin n → Fin n → ℂ) :=
  (show 𝕄 →ₗ[ℂ] (Fin n → Fin n → ℂ) from
    { toFun := fun M => M, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  ).toContinuousLinearMap

theorem ddet_mul (M K : 𝕄) :
    detRow.linearDeriv (rows M) (rows (K*M)) = M.det * K.trace := by
  rw [ContinuousMultilinearMap.linearDeriv_apply,Matrix.trace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (M.updateRow i ((K*M) i)).det = M.det * K i i
  have h : (K*M) i = ∑ j, K i j • M j := by
    funext l
    simp [Matrix.mul_apply,Finset.sum_apply]
  rw [h,Matrix.det_updateRow_sum,smul_eq_mul,mul_comm]

variable {G : ℂ → Matrix (Fin n) (Fin n) ℂ} {x : ℂ}

theorem ddet_inv (hg : DifferentiableAt ℝ G x) (hu : IsUnit (G x)) (v : ℂ) :
    DifferentiableAt ℝ (fun z => (G z).det) x ∧
    fderiv ℝ (fun z => (G z).det) x v =
      (G x).det * (fderiv ℝ G x v * Ring.inverse (G x)).trace := by
  let a := rows (n := n)
  have h := (((detRow.hasFDerivAt (a (G x))).comp (G x) a.hasFDerivAt).restrictScalars ℝ).comp x
    hg.hasFDerivAt
  refine ⟨h.differentiableAt,?_⟩
  have e := DFunLike.congr_fun h.fderiv v
  change fderiv ℝ (fun z => (G z).det) x v =
    detRow.linearDeriv (rows (G x)) (rows (fderiv ℝ G x v)) at e
  rw [e,← ddet_mul,Matrix.mul_assoc,Ring.inverse_mul_cancel _ hu,Matrix.mul_one]

def mat10 (G : ℂ → 𝕄) (x : ℂ) : 𝕄 :=
  (2:ℂ)⁻¹ • (fderiv ℝ G x 1 - I • fderiv ℝ G x I)

def mat01 (G : ℂ → 𝕄) (x : ℂ) : 𝕄 :=
  (2:ℂ)⁻¹ • (fderiv ℝ G x 1 + I • fderiv ℝ G x I)

theorem d10_det (hg : DifferentiableAt ℝ G x) (hu : IsUnit (G x)) :
    d10 (fun z => (G z).det) x = (G x).det * (mat10 G x * Ring.inverse (G x)).trace := by
  rw [d10,(ddet_inv hg hu 1).2,(ddet_inv hg hu I).2,mat10,smul_mul_assoc,
    sub_mul,smul_mul_assoc,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem del_ofReal (f : ℂ → ℝ) (df : DifferentiableAt ℝ f x) :
    del f x = d10 (fun y => (f y : ℂ)) x := by
  have h := ofRealCLM.hasFDerivAt.comp x df.hasFDerivAt
  change conj ((2:ℂ)⁻¹ * (fderiv ℝ (ofRealCLM ∘ f) x 1 + I * fderiv ℝ (ofRealCLM ∘ f) x I)) =
    d10 (ofRealCLM ∘ f) x
  rw [d10,h.fderiv]
  simp [sub_eq_add_neg,map_ofNat]

theorem del_log (f : ℂ → ℝ) (df : DifferentiableAt ℝ f x) (h : f x ≠ 0) :
    del (fun z => Real.log (f z)) x = del f x / (f x : ℂ) := by
  rw [del_ofReal _ (df.log h),del_ofReal _ df]
  change d10 (ofRealCLM ∘ (fun z => Real.log (f z))) x = d10 (ofRealCLM ∘ f) x / _
  rw [d10,d10,(ofRealCLM.hasFDerivAt.comp x (df.hasFDerivAt.log h)).fderiv,
    (ofRealCLM.hasFDerivAt.comp x df.hasFDerivAt).fderiv]
  simp [div_eq_mul_inv]
  ring

def detLog (G : ℂ → 𝕄) (z : ℂ) : ℝ := Real.log (G z).det.re

theorem del_detLog (hg : DifferentiableAt ℝ G x) (hu : IsUnit (G x))
    (hr : ∀ z, ((G z).det.re : ℂ) = (G z).det) :
    del (detLog G) x = (mat10 G x * Ring.inverse (G x)).trace := by
  have hv := (ddet_inv hg hu 1).1
  have h := ((Matrix.isUnit_iff_isUnit_det (G x)).mp hu).ne_zero
  have hx : (G x).det.re ≠ 0 := by
    intro he
    apply h
    rw [← hr x,he,ofReal_zero]
  have d : DifferentiableAt ℝ (fun z => (G z).det.re) x := reCLM.differentiableAt.comp x hv
  unfold detLog
  rw [del_log _ d hx,del_ofReal _ d,
    show (fun z => ((G z).det.re : ℂ)) = (fun z => (G z).det) from funext hr,
    d10_det hg hu,hr,mul_div_cancel_left₀ _ h]

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature