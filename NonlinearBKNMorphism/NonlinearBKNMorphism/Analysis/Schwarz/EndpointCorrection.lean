import NonlinearBKNMorphism.Analysis.Schwarz.OmoriYau
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Matching a holomorphic endpoint in a path variation

The correction is affine in time and vanishes to second order in the
complex parameter at zero. It matches the prescribed endpoint exactly
without changing either the displacement field or its time derivative.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace NonlinearBKNMorphism.Schwarz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def variedPath (a b : ℝ) (c W : ℝ → V) (Z : ℂ → V) (z : ℂ) (t : ℝ) : V :=
  c t + z • W t + ((t-a)/(b-a)) • (Z z - c b - z • W b)

def variedSpeed (a b : ℝ) (c W : ℝ → V) (Z : ℂ → V) (z : ℂ) (t : ℝ) : V :=
  deriv c t + z • deriv W t + (b-a)⁻¹ • (Z z - c b - z • W b)

variable {a b t : ℝ} {c W : ℝ → V} {Z : ℂ → V}

theorem variedPath_initial (a b : ℝ) (c W : ℝ → V) (Z : ℂ → V) (z : ℂ) :
    variedPath a b c W Z z a = c a + z • W a := by simp [variedPath]

theorem variedPath_final (hab : a < b) (c W : ℝ → V) (Z : ℂ → V) (z : ℂ) :
    variedPath a b c W Z z b = Z z := by
  rw [variedPath,div_self (sub_ne_zero.mpr hab.ne'),one_smul]
  abel

theorem variedPath_zero (a : ℝ) (W : ℝ → V) (h : Z 0 = c b) (t : ℝ) :
    variedPath a b c W Z 0 t = c t := by simp [variedPath,h]

theorem variedSpeed_zero (a : ℝ) (W : ℝ → V) (h : Z 0 = c b) (t : ℝ) :
    variedSpeed a b c W Z 0 t = deriv c t := by simp [variedSpeed,h]

theorem variedPath_deriv (a b : ℝ) (hc : DifferentiableAt ℝ c t)
    (hw : DifferentiableAt ℝ W t) (Z : ℂ → V) (z : ℂ) :
    deriv (variedPath a b c W Z z) t = variedSpeed a b c W Z z t := by
  have h : HasDerivAt (fun r => (r-a)/(b-a)) (b-a)⁻¹ t := by
    simpa using (((hasDerivAt_id' t).sub_const a).div_const (b-a))
  exact ((hc.hasDerivAt.add (hw.hasDerivAt.const_smul z)).add
    (h.smul_const (Z z - c b - z • W b))).deriv

theorem variedPath_smooth (a b : ℝ) (hc : ContDiffAt ℝ ∞ c t)
    (hw : ContDiffAt ℝ ∞ W t) (Z : ℂ → V) (z : ℂ) :
    ContDiffAt ℝ ∞ (variedPath a b c W Z z) t := by
  unfold variedPath
  simp only [div_eq_mul_inv]
  fun_prop

theorem variedPath_joint (a b : ℝ) (hc : ContDiffAt ℝ ∞ c t)
    (hw : ContDiffAt ℝ ∞ W t) (h : ContDiffAt ℂ ∞ Z 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ × ℝ => variedPath a b c W Z w.1 w.2) (0,t) := by
  have h' := h.restrict_scalars ℝ
  unfold variedPath
  simp only [div_eq_mul_inv]
  fun_prop

theorem variedSpeed_joint (a b : ℝ) (hc : ContDiffAt ℝ ∞ c t)
    (hw : ContDiffAt ℝ ∞ W t) (h : ContDiffAt ℂ ∞ Z 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ × ℝ => variedSpeed a b c W Z w.1 w.2) (0,t) := by
  have h' := h.restrict_scalars ℝ
  have d := hc.derivWithin (m := ∞) (by simp)
  have e := hw.derivWithin (m := ∞) (by simp)
  unfold variedSpeed
  fun_prop

private theorem correction_zero (h : HasDerivAt Z (W b) 0) (v : V) (r : ℝ) :
    HasDerivAt (fun z => r • (Z z - v - z • W b)) 0 0 := by
  have hc := ((h.sub_const v).sub ((hasDerivAt_id' (0:ℂ)).smul_const (W b))).const_smul r
  simp only [one_smul,sub_self,smul_zero] at hc
  exact hc

theorem variedPath_hol (a : ℝ) (c : ℝ → V) (h : ContDiffAt ℂ ∞ Z 0)
    (hd : deriv Z 0 = W b) (t : ℝ) :
    ContDiffAt ℂ ∞ (fun z => variedPath a b c W Z z t) 0 ∧
    deriv (fun z => variedPath a b c W Z z t) 0 = W t := by
  constructor
  · unfold variedPath
    fun_prop
  · have hh : HasDerivAt Z (W b) 0 := hd ▸ (h.differentiableAt (by simp)).hasDerivAt
    have hc := (((hasDerivAt_id' (0:ℂ)).smul_const (W t)).const_add (c t)).add
      (correction_zero hh (c b) ((t-a)/(b-a)))
    simp only [one_smul,add_zero] at hc
    exact hc.deriv

theorem variedSpeed_hol (a : ℝ) (c : ℝ → V) (h : ContDiffAt ℂ ∞ Z 0)
    (hd : deriv Z 0 = W b) (t : ℝ) :
    ContDiffAt ℂ ∞ (fun z => variedSpeed a b c W Z z t) 0 ∧
    deriv (fun z => variedSpeed a b c W Z z t) 0 = deriv W t := by
  constructor
  · unfold variedSpeed
    fun_prop
  · have hh : HasDerivAt Z (W b) 0 := hd ▸ (h.differentiableAt (by simp)).hasDerivAt
    have hc := (((hasDerivAt_id' (0:ℂ)).smul_const (deriv W t)).const_add (deriv c t)).add
      (correction_zero hh (c b) (b-a)⁻¹)
    simp only [one_smul,add_zero] at hc
    exact hc.deriv

end NonlinearBKNMorphism.Schwarz

