import ComplexFiberBundle.Geometry.Mabuchi.UniformRicciBound
import ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {A Ω : Forms n Y}

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain diffDerivative from
  ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

variable {f g : Coord n → ℝ} {z : Coord n}

theorem ddc_eq_curv (u : Y → ℝ) (c : Patch n Y) (z v w : Coord n) :
    ddc u c z v w = curv (u ∘ c.param) z v w := (curv_apply _ _ _ _).symm

theorem traceA_add (M U V : Bilinear n) : traceA M (U+V) = traceA M U + traceA M V := by
  simp only [traceA,add_apply,mul_add,Finset.sum_add_distrib]

theorem traceA_sub (M U V : Bilinear n) : traceA M (U-V) = traceA M U - traceA M V := by
  simp only [traceA,sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem traceA_smul (M : Bilinear n) (t : ℝ) (U : Bilinear n) :
    traceA M (t • U) = t * traceA M U := by
  simp only [traceA,smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem traceA_neg (M U : Bilinear n) : traceA M (-U) = -traceA M U := by
  simp only [traceA,neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem traceA_zero (M : Bilinear n) : traceA M 0 = 0 := by simp [traceA]

theorem curv_const (t : ℝ) (z : Coord n) : curv (fun _ => t) z = 0 := by
  ext a b
  simp [curv_apply]

theorem curv_congr (h : f =ᶠ[𝓝 z] g) : curv f z = curv g z := by
  have he : fderiv ℝ f =ᶠ[𝓝 z] fderiv ℝ g :=
    h.eventually_nhds.mono fun x hx => (show f =ᶠ[𝓝 x] g from hx).fderiv_eq
  rw [curv,curv,he.fderiv_eq]

theorem curv_lin (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (p q : ℝ) :
    curv (fun x => p * f x + q * g x) z = p • curv f z + q • curv g z := by
  have he : fderiv ℝ (fun y => p * f y + q * g y) =ᶠ[𝓝 z]
      fun y => p • fderiv ℝ f y + q • fderiv ℝ g y := by
    filter_upwards [((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
      ((hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with y h k
    exact ((h.differentiableAt_one.hasFDerivAt.const_smul p).add
      (k.differentiableAt_one.hasFDerivAt.const_smul q)).fderiv
  have hh := ((diffDerivative hf).hasFDerivAt.const_smul p).add
    ((diffDerivative hg).hasFDerivAt.const_smul q)
  have hk : fderiv ℝ (fun y => p • fderiv ℝ f y + q • fderiv ℝ g y) z =
      p • fderiv ℝ (fderiv ℝ f) z + q • fderiv ℝ (fderiv ℝ g) z := hh.fderiv
  ext a b
  simp only [curv_apply,he.fderiv_eq,hk,add_apply,smul_apply,smul_eq_mul]
  ring

theorem curv_add (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    curv (fun x => f x + g x) z = curv f z + curv g z := by
  simpa using curv_lin hf hg 1 1

theorem curv_sub (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    curv (fun x => f x - g x) z = curv f z - curv g z := by
  have h := curv_lin hf hg 1 (-1)
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at h
  rw [h]
  ext a b
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
  ring

theorem curv_const_mul (hf : ContDiffAt ℝ ∞ f z) (t : ℝ) :
    curv (fun x => t * f x) z = t • curv f z := by
  have h := curv_lin hf hf t 0
  simp only [zero_mul,add_zero] at h
  rw [h]
  ext a b
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem curv_smul (hf : ContDiffAt ℝ ∞ f z) (t : ℝ) :
    curv (t • f) z = t • curv f z := curv_const_mul hf t

theorem curv_neg (hf : ContDiffAt ℝ ∞ f z) :
    curv (fun x => - f x) z = -curv f z := by
  have h := curv_const_mul hf (-1)
  simp only [neg_one_mul] at h
  rw [h]
  ext a b
  simp only [neg_apply,smul_apply,smul_eq_mul]
  ring

/-- The quadratic term in the scalar chain rule for i∂∂̄. -/
def gradientForm (f : Coord n → ℝ) (z : Coord n) : Bilinear n :=
  let d := fderiv ℝ f z
  let dj := d.comp (J n)
  (2:ℝ)⁻¹ • (dj.smulRight d - d.smulRight dj)

theorem gradientForm_apply (f : Coord n → ℝ) (z a b : Coord n) :
    gradientForm f z a b =
      (fderiv ℝ f z (J n a) * fderiv ℝ f z b - fderiv ℝ f z a * fderiv ℝ f z (J n b)) / 2 := by
  simp [gradientForm,smul_apply,smul_eq_mul]
  ring

theorem gradientForm_nonneg (f : Coord n → ℝ) (z a : Coord n) :
    0 ≤ gradientForm f z a (J n a) := by
  rw [gradientForm_apply,J_sq,map_neg]
  nlinarith [sq_nonneg (fderiv ℝ f z (J n a)),sq_nonneg (fderiv ℝ f z a)]

private theorem real_second {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (x a b : ℝ) :
    fderiv ℝ (fderiv ℝ χ) x a b = deriv (deriv χ) x * a * b := by
  let ev := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have h₁ : fderiv ℝ (deriv χ) x = ev.comp (fderiv ℝ (fderiv ℝ χ) x) :=
    (ev.hasFDerivAt.comp x (diffDerivative hχ.contDiffAt).hasFDerivAt).fderiv
  have h₂ : deriv (deriv χ) x = fderiv ℝ (fderiv ℝ χ) x 1 1 := by
    change fderiv ℝ (deriv χ) x 1 = _
    rw [h₁]
    rfl
  rw [h₂]
  calc
    _ = fderiv ℝ (fderiv ℝ χ) x (a • (1 : ℝ)) (b • (1 : ℝ)) := by simp
    _ = _ := by rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]; ring

private theorem real_first (χ : ℝ → ℝ) (x a : ℝ) :
    fderiv ℝ χ x a = deriv χ x * a := by
  change _ = fderiv ℝ χ x 1 * a
  simpa only [smul_eq_mul,mul_one,mul_comm] using map_smul (fderiv ℝ χ x) a (1:ℝ)

theorem curv_comp (hf : ContDiffAt ℝ ∞ f z) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    curv (χ ∘ f) z = deriv χ (f z) • curv f z + deriv (deriv χ) (f z) • gradientForm f z := by
  ext a b
  simp only [curv_apply,add_apply,smul_apply,smul_eq_mul,gradientForm_apply,J_apply,
    secondChain χ f z hχ.contDiffAt hf,real_second hχ,real_first χ]
  ring

theorem traceA_curv_comp (hA : Kahler A) (c : Patch n Y) (hz : z ∈ c.dom)
    (hf : ContDiffAt ℝ ∞ f z) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ∃ E : ℝ, 0 ≤ E ∧ traceA (A c z) (curv (χ ∘ f) z) =
      deriv χ (f z) * traceA (A c z) (curv f z) + deriv (deriv χ) (f z) * E := by
  refine ⟨traceA (A c z) (gradientForm f z),?_,?_⟩
  · exact traceA_nonneg_of_semipos hA c hz (by intro a; rw [gradientForm_apply]; ring)
      (gradientForm_nonneg _ _)
  · rw [curv_comp hf χ hχ,traceA_add,traceA_smul,traceA_smul]

/-- Exponentiating the negative of a potential leaves a nonnegative
quadratic correction in the trace. -/
theorem traceA_curv_exp_neg (hA : Kahler A) (c : Patch n Y) (hz : z ∈ c.dom)
    (hf : ContDiffAt ℝ ∞ f z) {δ : ℝ} (hδ : 0 ≤ δ) :
    -(δ * Real.exp (-f z)) * traceA (A c z) (curv f z) ≤
      traceA (A c z) (curv (fun y => δ * Real.exp (-f y)) z) := by
  let χ := fun t => δ * Real.exp (-t)
  have hχ : ContDiff ℝ ∞ χ := by unfold χ; fun_prop
  have hd (t : ℝ) : HasDerivAt χ (-χ t) t := by
    simpa [χ] using (((hasDerivAt_id' t).neg.exp).const_mul δ)
  have hd' : deriv χ = fun t => -χ t := funext fun t => (hd t).deriv
  have hh : deriv (deriv χ) (f z) = χ (f z) := by
    rw [hd']
    simpa using (hd (f z)).neg.deriv
  obtain ⟨E,hE,he⟩ := traceA_curv_comp hA c hz hf χ hχ
  rw [hh,(hd _).deriv] at he
  change -χ (f z) * traceA (A c z) (curv f z) ≤ traceA (A c z) (curv (χ ∘ f) z)
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hδ (Real.exp_pos _).le) hE)

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
