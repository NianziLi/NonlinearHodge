import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import ComplexFiberBundle.Geometry.HodgeVariation.GramProjection

noncomputable section
open Filter Complex
open scoped ComplexConjugate Topology InnerProductSpace ContDiff Matrix
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped Matrix.Norms.Operator
variable {n : ℕ}
local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ
local notation "⟪" a ", " b "⟫" => inner ℂ a b

def logGram (e : Fin n → E) : ℝ := Real.log (Matrix.gram ℂ e).det.re

theorem gram_re_ne_zero {e : Fin n → E} (he : LinearIndependent ℂ e) :
    (Matrix.gram ℂ e).det.re ≠ 0 := by
  open scoped ComplexOrder in
    have h := (Matrix.posDef_gram_iff_linearIndependent.mpr he).det_pos.ne'
    intro h'
    apply h
    rw [← show ((Matrix.gram ℂ e).det.re : ℂ) = (Matrix.gram ℂ e).det from cross_real e,h',
      ofReal_zero]

theorem logGram_change {e e' : Fin n → E} (he : LinearIndependent ℂ e)
    (K : 𝕄) (hk : K.det ≠ 0) (U : E → E) (hu : ∀ v w, ⟪U v,U w⟫ = ⟪v,w⟫)
    (h : ∀ i, e' i = U (∑ j, K j i • e j)) :
    logGram e' = logGram e + Real.log (‖K.det‖ ^ 2) := by
  have hm : Matrix.gram ℂ e' = Kᴴ * Matrix.gram ℂ e * K := by
    rw [← show cross (byFrame e K) (byFrame e K) = Kᴴ * Matrix.gram ℂ e * K from
      cross_change e e K]
    ext i j
    rw [Matrix.gram_apply,h,h,hu]
    rfl
  have det : (Matrix.gram ℂ e').det = (Matrix.gram ℂ e).det * (normSq K.det : ℂ) := by
    rw [hm,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,star_def,← mul_conj]
    ring
  rw [logGram,logGram,det,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
    Real.log_mul (gram_re_ne_zero he) (normSq_pos.mpr hk).ne',normSq_eq_norm_sq]

def ofRows : (Fin n → Fin n → ℂ) →L[ℂ] 𝕄 :=
  (show (Fin n → Fin n → ℂ) →ₗ[ℂ] 𝕄 from
    { toFun := fun v => Matrix.of v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  ).toContinuousLinearMap

theorem cross_differentiable {s t : ℂ → Fin n → E} {x : ℂ}
    (hs : ∀ i, DifferentiableAt ℝ (fun y => s y i) x)
    (ht : ∀ i, DifferentiableAt ℝ (fun y => t y i) x) :
    DifferentiableAt ℝ (fun y => cross (s y) (t y)) x := by
  let g := fun y i j => ⟪s y i,t y j⟫
  have d : DifferentiableAt ℝ g x :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => (hs i).inner ℂ (ht j)
  exact ((ofRows (n:=n)).restrictScalars ℝ).differentiableAt.comp x d

theorem logGram_smooth {s : ℂ → Fin n → E} {x : ℂ}
    (hs : ∀ i, ContDiffAt ℝ ∞ (fun y => s y i) x)
    (he : LinearIndependent ℂ (s x)) :
    ContDiffAt ℝ ∞ (fun z => logGram (s z)) x := by
  have h : ContDiffAt ℝ ∞ (fun y => (Matrix.gram ℂ (s y)).det) x := by
    simp only [Matrix.det_apply,Matrix.gram_apply]
    apply ContDiffAt.sum
    intro σ _
    simp only [Units.smul_def, zsmul_eq_mul]
    apply contDiffAt_const.mul
    exact contDiffAt_prod fun i _ => (hs (σ i)).inner ℂ (hs i)
  exact (reCLM.contDiff.contDiffAt.comp x h).log (gram_re_ne_zero he)

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature