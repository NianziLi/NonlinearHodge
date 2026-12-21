import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernCircleAtlas
import NonlinearBKNMorphism.Examples.Sections.Torus

/-!
# Line factors for a projectively flat ruled surface

The first factor is the degree-one theta factor on the square torus.
The second factor compares homogeneous representatives after diagonal
unitary transport. Its reciprocal is the coordinate change on O(1).
-/

noncomputable section
open Set Complex
open scoped ContDiff
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace NonlinearBKNMorphism.Polarized.Jumping.Factors
open Examples

set_option maxHeartbeats 650000

def theta (c z : ℂ) : ℂ :=
  exp (Real.pi * (c.im : ℂ) ^ 2 - 2 * Real.pi * I * c.im * z)

theorem theta_ne (c z : ℂ) : theta c z ≠ 0 := exp_ne_zero _

theorem theta_hol (c : ℂ) : ContDiff ℂ ∞ (theta c) := by
  unfold theta
  fun_prop

theorem theta_add {c d : ℂ} (hc : c ∈ Square.lattice) (hd : d ∈ Square.lattice) (z : ℂ) :
    theta d (z+c) * theta c z = theta (c+d) z := by
  obtain ⟨m,hm⟩ := ((Square.lattice_iff c).mp hc).1
  obtain ⟨n,hn⟩ := ((Square.lattice_iff d).mp hd).2
  unfold theta
  rw [← Complex.exp_add]
  conv_rhs => rw [← mul_one (exp _),← exp_int_mul_two_pi_mul_I (-(m*n)),← Complex.exp_add]
  congr 1
  rw [add_im,ofReal_add,Int.cast_neg,Int.cast_mul,
    ← Complex.ofReal_intCast m,← Complex.ofReal_intCast n,hm,hn]
  conv_lhs => rw [show z+c = z + ((c.re : ℂ) + c.im * I) by rw [Complex.re_add_im]]
  linear_combination -2 * (Real.pi : ℂ) * d.im * c.im * Complex.I_mul_I

theorem theta_weight (c z : ℂ) :
    (z+c).im ^ 2 = z.im ^ 2 + height (theta c z) := by
  rw [height,theta,norm_exp,Real.log_exp]
  simp only [add_im,sub_re,mul_re,mul_im,ofReal_re,ofReal_im, I_re,I_im,
    Complex.re_ofNat,Complex.im_ofNat,pow_two]
  have hp := Real.pi_ne_zero
  field_simp
  ring

/-- Parameter of the transformed line in chart j. -/
def read (i j : Bool) (r w : ℂ) : ℂ :=
  (if j then r⁻¹ else r)⁻¹ * (if i = j then w else w⁻¹)

/-- Factor relating the normalized representatives, before taking the dual. -/
def line (i j : Bool) (r w : ℂ) : ℂ :=
  if j then r⁻¹ * (if i then 1 else w) else if i then w else 1

theorem line_ne (i j : Bool) {r w : ℂ} (hr : r ≠ 0) (hw : i ≠ j → w ≠ 0) :
    line i j r w ≠ 0 := by
  cases i <;> cases j <;> simp_all [line]

theorem line_hol (i j : Bool) (r : ℂ) : ContDiff ℂ ∞ (line i j r) := by
  cases i <;> cases j <;> unfold line <;> simp <;> fun_prop

theorem line_add (i j k : Bool) {r s w : ℂ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hw : i ≠ j → w ≠ 0) :
    line j k s (read i j r w) * line i j r w = line i k (r*s) w := by
  cases i <;> cases j <;> cases k <;> simp_all [line,read] <;> field_simp

def weight (w : ℂ) : ℝ := Real.log (1 + ‖w‖^2) / (2 * Real.pi)

private theorem weight_inv {w : ℂ} (hw : w ≠ 0) :
    weight w⁻¹ = weight w - height w := by
  have hn := norm_ne_zero_iff.mpr hw
  have he : 1 + ‖w‖⁻¹ ^ 2 = (1 + ‖w‖^2) / ‖w‖^2 := by field_simp; ring
  rw [weight,weight,height,norm_inv,he,Real.log_div (by positivity) (pow_ne_zero 2 hn),
    Real.log_pow]
  push_cast
  ring

theorem line_weight (i j : Bool) {r w : ℂ} (hr : ‖r‖ = 1) (hw : i ≠ j → w ≠ 0) :
    weight (read i j r w) = weight w - height (line i j r w) := by
  have h (t : ℂ) : weight (r * t) = weight t := by simp [weight,hr]
  have h' (t : ℂ) : weight (r⁻¹ * t) = weight t := by simp [weight,hr]
  cases i <;> cases j <;> simp [read,line,h,h',height,hr]
  all_goals exact weight_inv (hw (by decide))

def factor (i j : Bool) (r c z w : ℂ) := theta c z / line i j r w

theorem factor_ne (i j : Bool) {r c z w : ℂ} (hr : r ≠ 0) (hw : i ≠ j → w ≠ 0) :
    factor i j r c z w ≠ 0 :=
  div_ne_zero (theta_ne c z) (line_ne i j hr hw)

theorem factor_add (i j k : Bool) {r s c d z w : ℂ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hc : c ∈ Square.lattice) (hd : d ∈ Square.lattice) (hw : i ≠ j → w ≠ 0) :
    factor j k s d (z+c) (read i j r w) * factor i j r c z w =
      factor i k (r*s) (c+d) z w := by
  rw [factor,factor,factor,div_mul_div_comm,theta_add hc hd,line_add i j k hr hs hw]

theorem factor_weight (i j : Bool) {r : ℂ} (hr : ‖r‖ = 1)
    (c z w : ℂ) (hw : i ≠ j → w ≠ 0) :
    (z+c).im ^ 2 + weight (read i j r w) =
      z.im ^ 2 + weight w + height (factor i j r c z w) := by
  have hn := line_ne i j (norm_ne_zero_iff.mp (show ‖r‖ ≠ 0 by rw [hr]; exact one_ne_zero)) hw
  rw [theta_weight,line_weight i j hr hw,factor,height,height,height,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr (theta_ne _ _)) (norm_ne_zero_iff.mpr hn)]
  ring

end NonlinearBKNMorphism.Polarized.Jumping.Factors

