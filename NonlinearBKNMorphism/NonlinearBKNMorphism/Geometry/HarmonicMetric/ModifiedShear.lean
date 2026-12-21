import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModifiedLattice
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Projective shear in the elementary modification

In the affine coordinate of the modified projective bundle the lattice
action has linear part `a t ^ (2*m)`. Its translation part can be written as
a difference quotient. For one generator this is the regular product
`a t * c t`, including at the central fiber. The group law then gives
regularity of the entire family of translations.
-/

noncomputable section
open Filter Topology
open scoped ContDiff

namespace NonlinearBKNMorphism.Polarized.Jumping.Lattice

def shear (m : ℤ) (t : ℂ) : ℂ := (a t ^ (2 * m) - 1) / t

@[simp] theorem shear_zero (m : ℤ) : shear m 0 = 0 := div_zero _

@[simp] theorem shear_zero_left (t : ℂ) : shear 0 t = 0 := by simp [shear]

theorem shear_add (m n : ℤ) {t : ℂ} (h : t ∈ domain) :
    shear (m+n) t = shear m t + a t ^ (2*m) * shear n t := by
  have hn : a t ≠ 0 := div_ne_zero h.1 h.2
  unfold shear
  rw [mul_add, zpow_add₀ hn]
  ring

theorem shear_one {t : ℂ} (h : t ∈ domain) : shear 1 t = a t * c t := by
  by_cases ht : t = 0
  · subst t
    simp [c]
  have e : a t ^ 2 - 1 = a t * (a t - b t) := by
    rw [mul_sub, ab h, sq]
  unfold shear
  rw [mul_one, zpow_ofNat, e, difference h, div_eq_iff ht]
  ring

theorem shear_succ (n : ℤ) {t : ℂ} (h : t ∈ domain) :
    shear (n+1) t = shear 1 t + a t ^ 2 * shear n t := by
  rw [add_comm n, shear_add 1 n h, mul_one, zpow_ofNat]

theorem shear_pred (n : ℤ) {t : ℂ} (h : t ∈ domain) :
    shear (n-1) t = (shear n t - shear 1 t) / a t ^ 2 := by
  have hn : a t ≠ 0 := div_ne_zero h.1 h.2
  have he := shear_succ (n-1) h
  rw [sub_add_cancel] at he
  rw [eq_div_iff (pow_ne_zero _ hn), mul_comm]
  exact eq_sub_of_add_eq' he.symm

theorem shear_smooth_of_mem (m : ℤ) {t : ℂ} (h : t ∈ domain) :
    ContDiffAt ℂ ∞ (shear m) t := by
  have hp : ContDiffAt ℂ ∞ plus t := by unfold plus; fun_prop
  have hm : ContDiffAt ℂ ∞ minus t := by unfold minus; fun_prop
  have ha : ContDiffAt ℂ ∞ a t := hp.div hm h.2
  have hc : ContDiffAt ℂ ∞ c t :=
    (show ContDiffAt ℂ ∞ (fun z : ℂ => 4 * Complex.I * z) t by fun_prop).div
      (hp.mul hm) (mul_ne_zero h.1 h.2)
  have hs : ContDiffAt ℂ ∞ (shear 1) t :=
    (ha.mul hc).congr_of_eventuallyEq
      ((open_domain.eventually_mem h).mono fun _ hz => shear_one hz)
  have hn : a t ≠ 0 := div_ne_zero h.1 h.2
  induction m using Int.induction_on with
  | zero =>
    rw [show shear 0 = fun _ => 0 from funext shear_zero_left]
    exact contDiffAt_const
  | succ n ih =>
    exact (hs.add ((ha.pow 2).mul ih)).congr_of_eventuallyEq
      ((open_domain.eventually_mem h).mono fun _ hz => shear_succ _ hz)
  | pred n ih =>
    exact ((ih.sub hs).div (ha.pow 2) (pow_ne_zero _ hn)).congr_of_eventuallyEq
      ((open_domain.eventually_mem h).mono fun _ hz => shear_pred _ hz)

theorem shear_smooth (m : ℤ) : ContDiffAt ℂ ∞ (shear m) 0 :=
  shear_smooth_of_mem m (by simpa using real_mem 0)

end NonlinearBKNMorphism.Polarized.Jumping.Lattice
