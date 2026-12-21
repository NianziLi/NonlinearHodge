import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianParametrix
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

noncomputable section

open scoped ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lagScale (s : ℝ) (z : E) : ℝ := Real.sqrt s / (Real.sqrt s + ‖z‖)

def lagVector (s : ℝ) (z : E) : E := (Real.sqrt s + ‖z‖)⁻¹ • z

def phase (D : ℝ) (P : E →L[ℝ] E) (τ : ℝ) (q : E) : ℝ :=
  τ ^ 2 + ‖P q‖ ^ 2 / 4 - ‖q‖ ^ 2 / (4 * D ^ 2)

/-- Smooth extension of the quotient of Gaussians after division by
the fourth power of the normalized time variable. -/
def amplitude (D : ℝ) (P : E →L[ℝ] E) (τ : ℝ) (q : E) : ℝ :=
  let a := phase D P τ q
  let r := τ ^ 2 / a
  Real.exp 1 * a⁻¹ ^ 2 * (r⁻¹ ^ 2 * expNegInvGlue r)

theorem amplitude_smooth (D : ℝ) (P : E →L[ℝ] E) (τ : ℝ) (q : E)
    (h : 0 < phase D P τ q) :
    ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] E) × ℝ × E =>
      amplitude D p.1 p.2.1 p.2.2) (P,τ,q) := by
  have hg : ContDiff ℝ ∞ (fun r : ℝ => r⁻¹ ^ 2 * expNegInvGlue r) := by
    convert! expNegInvGlue.contDiff_polynomial_eval_inv_mul
      (n := ⊤) ((Polynomial.X : Polynomial ℝ) ^ 2) using 1
    funext r
    rw [Polynomial.eval_X_pow]
  let A := (E →L[ℝ] E) × ℝ × E
  let x : A := (P,τ,q)
  let a := fun p : A => phase D p.1 p.2.1 p.2.2
  have hq : ContDiffAt ℝ ∞ (fun p : A => p.2.2) x := contDiffAt_snd.comp x contDiffAt_snd
  have ht : ContDiffAt ℝ ∞ (fun p : A => p.2.1 ^ 2) x :=
    (contDiffAt_fst.comp x contDiffAt_snd).pow 2
  have ha : ContDiffAt ℝ ∞ a x :=
    (ht.add (((contDiffAt_fst.clm_apply hq).norm_sq ℝ).div_const 4)).sub
      ((hq.norm_sq ℝ).div_const _)
  exact (contDiffAt_const.mul ((ha.inv h.ne').pow 2)).mul
    (hg.contDiffAt.comp x (ht.div ha h.ne'))

theorem lagScale_norm_lagVector {s : ℝ} (hs : 0 < s) (z : E) :
    lagScale s z + ‖lagVector s z‖ = 1 := by
  have hp : 0 < Real.sqrt s + ‖z‖ := by positivity
  rw [lagScale,lagVector,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  field_simp

theorem phase_positive {L : ℝ} (hL : 1 ≤ L) (P : E →L[ℝ] E) (τ : ℝ) (q : E)
    (hP : ‖q‖ ≤ L * ‖P q‖) (h : τ + ‖q‖ = 1) : 0 < phase (2*L) P τ q := by
  have h₀ : 0 < L := by linarith
  have he : ‖q‖ ^ 2 / (4 * (2 * L) ^ 2) ≤ ‖P q‖ ^ 2 / 16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (L * ‖P q‖)^2 := pow_le_pow_left₀ (norm_nonneg q) hP _
      _ = _ := by ring
  unfold phase
  by_cases ht : τ = 0
  · have hh : ‖P q‖ ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hP
      linarith
    nlinarith [sq_pos_of_ne_zero hh]
  · nlinarith [sq_pos_of_ne_zero ht,sq_nonneg ‖P q‖]

private theorem amplitude_formula (D : ℝ) (P : E →L[ℝ] E) {τ : ℝ} (ht : 0 < τ)
    (q : E) (h : 0 < phase D P τ q) :
    τ ^ 4 * amplitude D P τ q = Real.exp (1 - phase D P τ q / τ ^ 2) := by
  have hp : 0 < τ ^ 2 / phase D P τ q := by positivity
  simp only [amplitude,expNegInvGlue,ite_eq_right hp.not_ge,inv_div]
  rw [sub_eq_add_neg,Real.exp_add]
  field_simp

theorem kernel_amplitude [FiniteDimensional ℝ E] (D : ℝ) (hD : 0 < D)
    (P : E →L[ℝ] E) {s : ℝ} (hs : 0 < s) (z : E)
    (h : 0 < phase D P (lagScale s z) (lagVector s z)) :
    kernel s (P z) = (D ^ Module.finrank ℝ E * lagScale s z ^ 4 *
      amplitude D P (lagScale s z) (lagVector s z)) * kernel (D ^ 2 * s) z := by
  let w := Real.sqrt s + ‖z‖
  have hw : 0 < w := by unfold w; positivity
  have ht : 0 < lagScale s z := div_pos (Real.sqrt_pos.mpr hs) hw
  have he : 1 - phase D P (lagScale s z) (lagVector s z) / lagScale s z ^ 2 +
      -‖z‖ ^ 2 / (4 * (D ^ 2 * s)) = -‖P z‖ ^ 2 / (4 * s) := by
    unfold phase lagScale lagVector
    rw [map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hw).le,
      div_pow,Real.sq_sqrt hs.le]
    field_simp
    ring
  have hd : Real.sqrt (4 * Real.pi * (D ^ 2 * s)) =
      D * Real.sqrt (4 * Real.pi * s) := by
    rw [show 4 * Real.pi * (D ^ 2 * s) = D ^ 2 * (4 * Real.pi * s) by ring,
      Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD.le]
  rw [mul_assoc (D ^ _) (lagScale s z ^ 4),amplitude_formula D P ht _ h,
    kernel,kernel,hd,mul_inv_rev,mul_pow,inv_pow]
  rw [show -‖P z‖ ^ 2 / (4 * s) = _ from he.symm,Real.exp_add]
  field_simp
  rw [← mul_pow,mul_one_div_cancel hD.ne',one_pow]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
