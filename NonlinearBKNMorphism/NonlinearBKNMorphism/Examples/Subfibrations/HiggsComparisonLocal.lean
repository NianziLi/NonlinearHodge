import NonlinearBKNMorphism.Examples.Subfibrations.HiggsComparisonAlgebra
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsComparisonCalculus
import NonlinearBKNMorphism.Analysis.Vanishing.Hermitian

/-!
# Local comparison identity on a Riemann surface

In holomorphic coordinates the Levi form of Re tr(H⁻¹K) is twice the
sum of two weighted squares. This includes the terms involving both
the Chern connection and the adjoint of the Higgs field.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Comparison

open Filter Matrix Complex Vanishing
open scoped Matrix ComplexOrder Topology ComplexConjugate ContDiff

section Euclidean
variable {f : ℂ → ℂ} {z : ℂ}

private theorem second_re (hf : ContDiffAt ℝ ∞ f z) (v : ℂ) :
    Vanishing.second (fun y => (f y).re) z v = (fderiv ℝ (fderiv ℝ f) z v v).re := by
  have he (w : ℂ) : Vanishing.second reCLM (f z) w = 0 := by
    unfold Vanishing.second
    simp
  rw [show (fun y => (f y).re) = reCLM ∘ f from rfl,
    second_comp_real (hf.of_le (by simp)) reCLM.contDiff.contDiffAt,
    he, zero_add, reCLM.fderiv]
  rfl

theorem levi_eq (hf : ContDiffAt ℝ ∞ f z) :
    levi (fun y => (f y).re) z 1 = 2 * (diff I (diff (-I) f) z).re := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h (a : ℂ) : fderiv ℝ (diff (-I) f) z a =
      (fderiv ℝ (fderiv ℝ f) z a 1 - I * fderiv ℝ (fderiv ℝ f) z a I) / 2 := by
    have h₁ := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
    have h₂ := hd.hasFDerivAt.clm_apply (hasFDerivAt_const I z)
    have h₃ := (h₁.add (h₂.const_mul (-I))).const_mul (2 : ℂ)⁻¹
    have he : diff (-I) f = fun w => (2 : ℂ)⁻¹ *
        (fderiv ℝ f w 1 + -I * fderiv ℝ f w I) := by
      funext w
      rw [diff,div_eq_inv_mul]
    rw [he]
    erw [h₃.fderiv]
    simp [sub_eq_add_neg,div_eq_inv_mul]
    ring
  rw [levi, second_re hf, second_re hf, smul_eq_mul,mul_one]
  rw [diff,h,h,(hf.isSymmSndFDerivAt (by simp)).eq I 1]
  simp only [Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.I_mul_re,
    Complex.sub_re,Complex.I_mul_im,Complex.sub_im]
  ring

end Euclidean

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    {H K A B P Q θ : Field ι} {i : ι} {z : ℂ}

theorem definite (hm : E.Metric H) (hz : z ∈ (E.e i).target) : (H i z).PosDef :=
  posDef (hm.hermitian i z hz) (hm.positive i z hz)

theorem smooth_connection (hm : E.Metric H) (he : E.Equations θ H A P)
    (hz : z ∈ (E.e i).target) : Smooth (A i) z := by
  have hs : Smooth (H i) z := hm.smooth i z hz
  refine ((hs.inv (definite hm hz).isUnit).mul (hs.diff (-I))).congr ?_
  filter_upwards [(E.e i).open_target.mem_nhds hz] with w hw
  have := (definite hm hw).isUnit.invertible
  rw [← he.chern i w hw, Matrix.inv_mul_cancel_left_of_invertible]

def comparison (H K : Field ι) : Field ι := fun i z => rel (H i z) (K i z)

theorem smooth_comparison (hm : E.Metric H) (km : E.Metric K)
    (hz : z ∈ (E.e i).target) : Smooth (comparison H K i) z :=
  (Smooth.inv (H := H i) (hm.smooth i z hz) (definite hm hz).isUnit).mul (km.smooth i z hz)

private theorem product_rule (t : ℂ) (hm : E.Metric H) (km : E.Metric K)
    (hz : z ∈ (E.e i).target) :
    dM t (K i) z = dM t (H i) z * comparison H K i z + H i z * dM t (comparison H K i) z := by
  rw [← dM_mul t (H := H i) (hm.smooth i z hz) (smooth_comparison hm km hz)]
  refine dM_congr ?_ t
  filter_upwards [(E.e i).open_target.mem_nhds hz] with w hw
  exact (mul_rel (definite hm hw) _).symm

theorem d_trace (hm : E.Metric H) (km : E.Metric K)
    (he : E.Equations θ H A P) (ke : E.Equations θ K B Q)
    (hz : z ∈ (E.e i).target) :
    diff (-I) (fun w => (comparison H K i w).trace) z =
      (comparison H K i z * (B i z - A i z)).trace := by
  rw [diff_trace _ (smooth_comparison hm km hz)]
  have h := product_rule (-I) hm km hz
  rw [← he.chern i z hz, ← ke.chern i z hz, Matrix.mul_assoc, ← Matrix.mul_add] at h
  have e : H i z * comparison H K i z = K i z := mul_rel (definite hm hz) _
  have d : comparison H K i z * B i z =
      A i z * comparison H K i z + dM (-I) (comparison H K i) z := by
    apply (definite hm hz).isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,e,h]
  rw [Matrix.mul_sub,d,trace_sub,trace_add,trace_mul_comm (A i z)]
  abel

theorem dbar_comparison (hm : E.Metric H) (km : E.Metric K)
    (he : E.Equations θ H A P) (ke : E.Equations θ K B Q)
    (hz : z ∈ (E.e i).target) :
    dM I (comparison H K i) z = (H i z)⁻¹ * (B i z - A i z)ᴴ * K i z := by
  have h := product_rule I hm km hz
  have dh := dM_hermitian (H := H i) (hm.smooth i z hz)
    (((E.e i).open_target.eventually_mem hz).mono fun w hw => hm.hermitian i w hw)
  have dk := dM_hermitian (H := K i) (km.smooth i z hz)
    (((E.e i).open_target.eventually_mem hz).mono fun w hw => km.hermitian i w hw)
  rw [dh,dk,← he.chern i z hz,← ke.chern i z hz,conjTranspose_mul,conjTranspose_mul,
    hm.hermitian i z hz, km.hermitian i z hz, Matrix.mul_assoc,
    show H i z * comparison H K i z = K i z from mul_rel (definite hm hz) _] at h
  have := (definite hm hz).isUnit.invertible
  apply (definite hm hz).isUnit.mul_right_inj.mp
  rw [← Matrix.mul_assoc, Matrix.mul_inv_cancel_left_of_invertible,
    conjTranspose_sub, Matrix.sub_mul]
  rw [eq_sub_iff_add_eq, add_comm]
  exact h.symm

def comparisonTrace (H K : Field ι) (i : ι) (z : ℂ) : ℝ :=
  (comparison H K i z).trace.re

theorem comparison_levi (hm : E.Metric H) (km : E.Metric K)
    (he : E.Equations θ H A P) (ke : E.Equations θ K B Q)
    (hz : z ∈ (E.e i).target) :
    levi (comparisonTrace H K i) z 1 =
      2 * (squared (H i z) (K i z) (B i z - A i z) +
        squared (H i z) (K i z) (P i z - Q i z)) := by
  have hs := smooth_comparison hm km hz
  have ha := smooth_connection hm he hz
  have hb := smooth_connection km ke hz
  have e : diff (-I) (fun w => (comparison H K i w).trace) =ᶠ[𝓝 z]
      fun w => (comparison H K i w * (B i w - A i w)).trace :=
    ((E.e i).open_target.eventually_mem hz).mono fun w hw => d_trace hm km he ke hw
  have d : diff I (diff (-I) (fun w => (comparison H K i w).trace)) z =
      diff I (fun w => (comparison H K i w * (B i w - A i w)).trace) z := by
    unfold diff
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1 + I * L I) / 2) (e.fderiv_eq (𝕜 := ℝ))
  unfold comparisonTrace
  rw [levi_eq hs.trace, d, diff_trace I (hs.mul (hb.sub ha)),
    dM_mul I hs (hb.sub ha), dM_sub I hb ha, dbar_comparison hm km he ke hz,
    neg_add_eq_zero.mp (he.hitchin i z hz), neg_add_eq_zero.mp (ke.hitchin i z hz),
    trace_add, add_re, comparison, higgs_square (definite hm hz) (definite km hz)
      (he.adjoint i z hz) (ke.adjoint i z hz)]
  rfl

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Comparison
