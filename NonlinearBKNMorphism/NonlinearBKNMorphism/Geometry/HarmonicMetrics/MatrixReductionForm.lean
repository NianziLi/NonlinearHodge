import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HermitianWeightedSquare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

noncomputable section
open Filter Topology Set
open scoped ContDiff Matrix.Norms.Frobenius
namespace ComplexFiberBundle.Geometry.HarmonicMetrics
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

abbrev HMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

local instance matrixTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance matrixModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule

def reductionForm (H R : E → HMat n) (x : E) : E →L[ℝ] HMat n :=
  (ContinuousLinearMap.mul ℝ (HMat n) (R x)).comp (fderiv ℝ H x)

@[simp] theorem reductionForm_apply (H R : E → HMat n) (x v : E) :
    reductionForm H R x v = R x * fderiv ℝ H x v := rfl

variable {H R : E → HMat n} {x : E}

theorem reductionForm_smooth (hH : ContDiffAt ℝ ∞ H x) (hR : ContDiffAt ℝ ∞ R x) :
    ContDiffAt ℝ ∞ (reductionForm H R) x := by
  exact (((ContinuousLinearMap.mul ℝ (HMat n)).contDiff.contDiffAt.comp x hR).clm_comp
    (hH.fderiv_right (by simp)))

theorem reductionForm_differentiableAt (hH : ContDiffAt ℝ ∞ H x)
    (hR : ContDiffAt ℝ ∞ R x) : DifferentiableAt ℝ (reductionForm H R) x :=
  (reductionForm_smooth hH hR).differentiableAt (by simp)

open Matrix
open scoped ComplexOrder

private theorem diff_eval {T : E → E →L[ℝ] HMat n} (h : DifferentiableAt ℝ T x)
    (u v : E) : fderiv ℝ (fun y => T y v) x u = fderiv ℝ T x u v := by
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

private theorem identity_HB {y : E} (h : H y * R y = 1) (v : E) :
    H y * reductionForm H R y v = fderiv ℝ H y v := by
  rw [reductionForm_apply,← mul_assoc,h,one_mul]

theorem reductionForm_second (hH : ContDiffAt ℝ ∞ H x) (hR : ContDiffAt ℝ ∞ R x)
    (hHR : ∀ᶠ y in 𝓝 x, H y * R y = 1) (u v : E) :
    let B := reductionForm H R
    H x * (fderiv ℝ B x u v + B x u * B x v) = fderiv ℝ (fderiv ℝ H) x u v := by
  let B := reductionForm H R
  have hb := reductionForm_differentiableAt hH hR
  have hd : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he : (fun y => H y * B y v) =ᶠ[𝓝 x] (fun y => fderiv ℝ H y v) :=
    hHR.mono fun _ h => identity_HB h v
  have h₁ : DifferentiableAt ℝ (fun y => B y v) x :=
    hb.clm_apply (differentiableAt_const v)
  have h₂ := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) u
  rw [fderiv_fun_mul' (hH.differentiableAt (by simp)) h₁,diff_eval hd] at h₂
  change H x * fderiv ℝ (fun y => B y v) x u + fderiv ℝ H x u * B x v = _ at h₂
  rw [diff_eval hb,← identity_HB hHR.self_of_nhds u] at h₂
  change H x * (fderiv ℝ B x u v + B x u * B x v) = _
  rw [mul_add,← mul_assoc]
  exact h₂

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem reductionForm_cancel (h : H x * R x = 1)
    {P Q : HMat n} (he : H x * P = H x * Q) : P = Q := by
  have he' := congrArg (R x * ·) he
  simpa only [← mul_assoc,mul_eq_one_comm.mp h,one_mul] using he'

theorem reductionForm_mc (hH : ContDiffAt ℝ ∞ H x) (hR : ContDiffAt ℝ ∞ R x)
    (hHR : ∀ᶠ y in 𝓝 x, H y * R y = 1) (u v : E) :
    let B := reductionForm H R
    fderiv ℝ B x u v - fderiv ℝ B x v u = -(B x u * B x v - B x v * B x u) := by
  have he := (reductionForm_second hH hR hHR u v).trans
    (((hH.isSymmSndFDerivAt (by simp)).eq u v).trans
      (reductionForm_second hH hR hHR v u).symm)
  have h := reductionForm_cancel hHR.self_of_nhds he
  dsimp only
  rw [neg_sub,sub_eq_sub_iff_add_eq_add]
  exact h.trans (add_comm _ _)

private theorem hermitian_D {F : E → HMat n}
    (he : ∀ᶠ y in 𝓝 x, (F y)ᴴ = F y) (u : E) :
    (fderiv ℝ F x u)ᴴ = fderiv ℝ F x u := by
  have h : (fun y => star (F y)) =ᶠ[𝓝 x] F := he
  exact DFunLike.congr_fun ((fderiv_star (𝕜 := ℝ) (f := F) (x := x)).symm.trans h.fderiv_eq) u

theorem reductionForm_selfAdjoint (hH : ContDiffAt ℝ ∞ H x) (hR : ContDiffAt ℝ ∞ R x)
    (hHR : ∀ᶠ y in 𝓝 x, H y * R y = 1) (hpos : ∀ᶠ y in 𝓝 x, (H y).PosDef)
    (u v : E) :
    let B := reductionForm H R
    let P := fderiv ℝ B x u v + (1/2 : ℝ) • (B x u * B x v - B x v * B x u)
    Pᴴ * H x = H x * P := by
  let B := reductionForm H R
  let P := fderiv ℝ B x u v + (1/2 : ℝ) • (B x u * B x v - B x v * B x u)
  let M := fderiv ℝ (fderiv ℝ H) x u v
  have he : ∀ᶠ y in 𝓝 x, (H y)ᴴ = H y := hpos.mono fun _ h => h.isHermitian.eq
  have hd : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hM : Mᴴ = M := by
    have hm : ∀ᶠ y in 𝓝 x, (fderiv ℝ H y v)ᴴ = fderiv ℝ H y v :=
      he.eventually_nhds.mono fun _ h => hermitian_D h v
    have hm' := hermitian_D (F := fun y => fderiv ℝ H y v) hm u
    rw [diff_eval hd] at hm'
    exact hm'
  have hB (w : E) : (B x w)ᴴ * H x = H x * B x w := by
    have h := hermitian_D he w
    rw [← identity_HB hHR.self_of_nhds w,conjTranspose_mul,he.self_of_nhds] at h
    exact h
  have hBB (a b : E) : (H x * (B x a * B x b))ᴴ = H x * (B x b * B x a) := by
    rw [conjTranspose_mul,conjTranspose_mul,he.self_of_nhds,mul_assoc,hB,
      ← mul_assoc,hB,mul_assoc]
  have hP : H x * P = M - (1/2 : ℝ) • (H x * (B x u * B x v) + H x * (B x v * B x u)) := by
    have ht : H x * (fderiv ℝ B x u v + B x u * B x v) = M :=
      reductionForm_second hH hR hHR u v
    rw [← ht]
    dsimp only [P]
    rw [mul_add,mul_smul_comm,mul_sub,mul_add]
    module
  change Pᴴ * H x = H x * P
  calc
    Pᴴ * H x = (H x * P)ᴴ := by rw [conjTranspose_mul,he.self_of_nhds]
    _ = H x * P := by
      rw [hP,conjTranspose_sub,hM,conjTranspose_smul,star_trivial,
        conjTranspose_add,hBB,hBB,add_comm (H x * (B x v * B x u))]

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
    {A T : F → HMat n} {H' R' : E → HMat n}

theorem reductionForm_comp (du : DifferentiableAt ℝ u x) (hA : DifferentiableAt ℝ A (u x))
    (eH : H' =ᶠ[𝓝 x] A ∘ u) (eR : R' =ᶠ[𝓝 x] T ∘ u) (v : E) :
    reductionForm H' R' x v = reductionForm A T (u x) (fderiv ℝ u x v) := by
  rw [reductionForm_apply,reductionForm_apply,eR.self_of_nhds,eH.fderiv_eq,
    fderiv_comp x hA du]
  rfl

theorem reductionForm_pull (hu : ContDiffAt ℝ ∞ u x)
    (hA : ContDiffAt ℝ ∞ A (u x)) (hT : ContDiffAt ℝ ∞ T (u x))
    (eH : H' =ᶠ[𝓝 x] A ∘ u) (eR : R' =ᶠ[𝓝 x] T ∘ u) (v s : E) (t : F)
    (he : fderiv ℝ (reductionForm A T) (u x) (fderiv ℝ u x v) (fderiv ℝ u x v) =
      reductionForm A T (u x) t) :
    fderiv ℝ (reductionForm H' R') x v v - reductionForm H' R' x s =
      reductionForm A T (u x) (fderiv ℝ (fderiv ℝ u) x v v + t - fderiv ℝ u x s) := by
  have du := hu.differentiableAt (by simp)
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have da := reductionForm_differentiableAt hA hT
  have db := reductionForm_differentiableAt ((hA.comp x hu).congr_of_eventuallyEq eH)
    ((hT.comp x hu).congr_of_eventuallyEq eR)
  have h : (fun y => reductionForm H' R' y v) =ᶠ[𝓝 x]
      fun y => (reductionForm A T ∘ u) y (fderiv ℝ u y v) := by
    filter_upwards [(hu.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      hu.continuousAt.eventually ((hA.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)),
      eH.eventually_nhds,eR.eventually_nhds] with y dy dy' e₁ e₂
    exact reductionForm_comp (dy.differentiableAt (by simp)) (dy'.differentiableAt (by simp)) e₁ e₂ v
  have huv : DifferentiableAt ℝ (fun y => fderiv ℝ u y v) x :=
    hu'.clm_apply (differentiableAt_const v)
  rw [reductionForm_comp du (hA.differentiableAt (by simp)) eH eR,← diff_eval db,h.fderiv_eq,
    fderiv_clm_apply (da.comp x du) huv,fderiv_comp x da du]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,map_sub,map_add,he]
  have hd : fderiv ℝ (fun y => fderiv ℝ u y v) x v = fderiv ℝ (fderiv ℝ u) x v v := by
    rw [fderiv_clm_apply hu' (differentiableAt_const v)]
    simp
  rw [hd]

theorem reductionForm_frame (du : DifferentiableAt ℝ u x)
    (hA : DifferentiableAt ℝ A (u x)) (hAT : A (u x) * T (u x) = 1)
    (h' : H' x * R' x = 1) (C C' : HMat n) (hC : C * C' = 1)
    (he : ∀ᶠ y in 𝓝 x, H' y = Cᴴ * A (u y) * C) (v : E) :
    reductionForm H' R' x v = C' * reductionForm A T (u x) (fderiv ℝ u x v) * C := by
  apply reductionForm_cancel h'
  rw [identity_HB h',he.self_of_nhds,← mul_assoc,← mul_assoc,mul_assoc (Cᴴ * A (u x)) C C',
    hC,mul_one,mul_assoc Cᴴ,identity_HB hAT]
  have hf : H' =ᶠ[𝓝 x] fun y => Cᴴ * (A ∘ u) y * C := he
  have hc : DifferentiableAt ℝ (fun y => Cᴴ * (A ∘ u) y) x :=
    (differentiableAt_const _).mul (hA.comp x du)
  rw [hf.fderiv_eq,fderiv_fun_mul' hc (differentiableAt_const C),
    fderiv_fun_mul' (differentiableAt_const Cᴴ) (hA.comp x du),fderiv_comp x hA du]
  simp

end Pullback

end ComplexFiberBundle.Geometry.HarmonicMetrics
