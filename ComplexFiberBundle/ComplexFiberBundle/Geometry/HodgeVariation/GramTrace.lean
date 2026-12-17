import Mathlib.Analysis.Matrix.Normed
import ComplexFiberBundle.Geometry.HodgeVariation.GramDet

noncomputable section
open Filter Complex
open scoped ComplexConjugate Topology InnerProductSpace ContDiff Matrix
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped Matrix.Norms.Operator
variable {n : ℕ}
local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ

variable {G H : ℂ → Matrix (Fin n) (Fin n) ℂ} {x : ℂ}

theorem entry_derivative (hg : DifferentiableAt ℝ G x) (i j : Fin n) (v : ℂ) :
    fderiv ℝ (fun z => (G z) i j) x v = fderiv ℝ G x v i j := by
  let h : 𝕄 →L[ℝ] ℂ :=
    (show 𝕄 →ₗ[ℝ] ℂ from
      { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    ).toContinuousLinearMap
  exact DFunLike.congr_fun (h.hasFDerivAt.comp x hg.hasFDerivAt).fderiv v

theorem entry10 (hg : DifferentiableAt ℝ G x) (i j : Fin n) :
    mat10 G x i j = d10 (fun z => G z i j) x := by
  rw [d10,entry_derivative hg,entry_derivative hg]
  rfl

theorem entry01 (hg : DifferentiableAt ℝ G x) (i j : Fin n) :
    mat01 G x i j = delBar (fun z => G z i j) x := by
  rw [delBar,entry_derivative hg,entry_derivative hg]
  rfl

theorem trace_derivative (hg : DifferentiableAt ℝ G x) (v : ℂ) :
    fderiv ℝ (fun z => (G z).trace) x v = (fderiv ℝ G x v).trace := by
  let h := (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  exact DFunLike.congr_fun (h.hasFDerivAt.comp x hg.hasFDerivAt).fderiv v

theorem trace01 (hg : DifferentiableAt ℝ G x) :
    delBar (fun z => (G z).trace) x = (mat01 G x).trace := by
  rw [delBar,trace_derivative hg,trace_derivative hg,mat01,
    Matrix.trace_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]

theorem lap_detLog (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y) (hx : G x = 1)
    (hr : ∀ z, ((G z).det.re : ℂ) = (G z).det)
    (hh : DifferentiableAt ℝ H x) (he : mat10 G =ᶠ[𝓝 x] H) :
    lap (detLog G) x = (mat01 H x - H x * mat01 G x).trace := by
  let K := fun y => H y * Ring.inverse (G y)
  have dg := hg.self_of_nhds
  have hi : IsUnit (G x) := hx.symm ▸ isUnit_one
  have hu : ∀ᶠ y in 𝓝 x, IsUnit (G y) :=
    dg.continuousAt.eventually (Units.isOpen.mem_nhds hi)
  have e : del (detLog G) =ᶠ[𝓝 x] (fun y => (K y).trace) := by
    filter_upwards [hg,hu,he] with y hd hy hθ
    rw [del_detLog hd hy hr,hθ]
  have di : HasFDerivAt (Ring.inverse : 𝕄 → 𝕄) (-ContinuousLinearMap.id ℝ 𝕄) (G x) := by
    rw [hx]
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : 𝕄ˣ)
    have e : ((ContinuousLinearMap.mulLeftRight ℝ 𝕄) 1) 1 = ContinuousLinearMap.id ℝ 𝕄 := by
      ext1 v
      change (1 : 𝕄) * v * 1 = v
      simp
    rw [← e]
    exact h
  have dk := hh.hasFDerivAt.mul' (di.comp x dg.hasFDerivAt)
  have d (v : ℂ) : fderiv ℝ K x v = fderiv ℝ H x v - H x * fderiv ℝ G x v := by
    have h := DFunLike.congr_fun dk.fderiv v
    change fderiv ℝ K x v = H x * -fderiv ℝ G x v +
      fderiv ℝ H x v * Ring.inverse (G x) at h
    rw [h,hx,Ring.inverse_one,Matrix.mul_one,mul_neg,add_comm,sub_eq_add_neg]
  change delBar (del (detLog G)) x = _
  rw [show delBar (del (detLog G)) x = delBar (fun y => (K y).trace) x by
        unfold delBar; rw [e.fderiv_eq],
      trace01 (G := K) dk.differentiableAt]
  simp only [mat01,d,mul_smul_comm,smul_sub,smul_add,mul_add]
  congr 1
  abel

def congruent (K : 𝕄) : 𝕄 →L[ℂ] 𝕄 where
  toFun M := Kᴴ * M * K
  map_add' M N := by simp only [mul_add,add_mul]
  map_smul' c M := by rw [mul_smul_comm,smul_mul_assoc]; rfl

theorem mat10_congruent (hg : DifferentiableAt ℝ G x) (K : 𝕄) :
    mat10 (congruent K ∘ G) x = congruent K (mat10 G x) := by
  have h := ((congruent K).restrictScalars ℝ).hasFDerivAt.comp x hg.hasFDerivAt
  unfold mat10
  rw [map_smul,map_sub,map_smul]
  exact congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· - ·) (DFunLike.congr_fun h.fderiv 1)
    (congrArg (I • ·) (DFunLike.congr_fun h.fderiv I)))

theorem mat01_congruent (hg : DifferentiableAt ℝ G x) (K : 𝕄) :
    mat01 (congruent K ∘ G) x = congruent K (mat01 G x) := by
  have h := ((congruent K).restrictScalars ℝ).hasFDerivAt.comp x hg.hasFDerivAt
  unfold mat01
  rw [map_smul,map_add,map_smul]
  exact congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· + ·) (DFunLike.congr_fun h.fderiv 1)
    (congrArg (I • ·) (DFunLike.congr_fun h.fderiv I)))

theorem lap_normalized (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y)
    (hr : ∀ z, ((G z).det.re : ℂ) = (G z).det)
    (hh : DifferentiableAt ℝ H x) (he : mat10 G =ᶠ[𝓝 x] H)
    (K : 𝕄) (hk : congruent K (G x) = 1) :
    lap (detLog G) x =
      (congruent K (mat01 H x) - congruent K (H x) * congruent K (mat01 G x)).trace := by
  have dg := hg.self_of_nhds
  have hg' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (congruent K ∘ G) y :=
    hg.mono fun y hy => ((congruent K).restrictScalars ℝ).differentiableAt.comp _ hy
  have hh' : DifferentiableAt ℝ (congruent K ∘ H) x :=
    ((congruent K).restrictScalars ℝ).differentiableAt.comp _ hh
  have he' : mat10 (congruent K ∘ G) =ᶠ[𝓝 x] congruent K ∘ H := by
    filter_upwards [hg,he] with y hy h
    rw [mat10_congruent hy,h]
    rfl
  have det (z : ℂ) : (congruent K (G z)).det = (normSq K.det : ℂ) * (G z).det := by
    change (Kᴴ * G z * K).det = _
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,star_def,← mul_conj]
    ring
  have hr' (z : ℂ) : ((congruent K (G z)).det.re : ℂ) = (congruent K (G z)).det := by
    rw [det,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,ofReal_mul,hr]
  have h := lap_detLog hg' hk hr' hh' he'
  rw [mat01_congruent hh,mat01_congruent dg] at h
  have hn : normSq K.det * (G x).det.re = 1 := by
    simpa using! congrArg Complex.re ((det x).symm.trans (by rw [hk,Matrix.det_one]))
  have hx := left_ne_zero_of_mul_eq_one hn
  have hy := right_ne_zero_of_mul_eq_one hn

  have eq : detLog (congruent K ∘ G) =ᶠ[𝓝 x] (fun y => Real.log (normSq K.det) + detLog G y) := by
    have hc : ContinuousAt (fun z => (G z).det.re) x := by
      have hd : Continuous (fun M : 𝕄 => M.det) := continuous_id.matrix_det
      exact continuous_re.continuousAt.comp (hd.continuousAt.comp dg.continuousAt)
    filter_upwards [hc.eventually_ne hy] with y hn'
    rw [detLog,Function.comp_apply,det,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      Real.log_mul hx hn']
    rfl
  have hdel : del (detLog (congruent K ∘ G)) =ᶠ[𝓝 x] del (detLog G) := by
    filter_upwards [eq.eventuallyEq_nhds] with y h'
    rw [del_congr h']
    unfold del delBar
    simp only [ofReal_add,fderiv_const_add]
  unfold lap delBar at h ⊢
  rw [hdel.fderiv_eq] at h
  exact h

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature