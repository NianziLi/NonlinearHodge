import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set Metric Filter
open scoped Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

/-- A path of nonzero secants with opposite end values. -/
structure Opposes (a : I → ℂ) : Prop where
  continuous : Continuous a
  nonzero : ∀ t, a t ≠ 0
  ends : a 1 = -a 0

/-- The imaginary part of a continuous logarithm lifts the angle. Its
increment is independent of the branch. Use zero if no such lift exists. -/
def increment (a : I → ℂ) : ℝ := by
  classical
  exact if h : ∃ g : I → ℂ, Continuous g ∧ ∀ t, Complex.exp (g t) = a t then
    (h.choose 1).im - (h.choose 0).im else 0

theorem Opposes.exists_log {a : I → ℂ} (h : Opposes a) :
    ∃ g : I → ℂ, Continuous g ∧ ∀ t, Complex.exp (g t) = a t := by
  let A : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨a t,h.nonzero t⟩,h.continuous.subtype_mk _⟩
  obtain ⟨g,hg,_⟩ := Complex.isCoveringMap_exp.exists_path_lifts A
    (Complex.log (a 0)) (Subtype.ext (Complex.exp_log (h.nonzero 0)).symm)
  exact ⟨g,g.continuous,fun t => congrArg Subtype.val (congrFun hg t)⟩

/-- Two logarithms differ by a constant on the connected interval. -/
theorem increment_eq {a g : I → ℂ} (hg : Continuous g)
    (ha : ∀ t, Complex.exp (g t) = a t) :
    increment a = (g 1).im - (g 0).im := by
  have h : ∃ f : I → ℂ, Continuous f ∧ ∀ t, Complex.exp (f t) = a t := ⟨g,hg,ha⟩
  rw [increment,dite_eq_left h]
  have hdiff (t : I) : Complex.exp (h.choose t - g t) = 1 :=
    Complex.exp_eq_exp_iff_exp_sub_eq_one.mp ((h.choose_spec.2 t).trans (ha t).symm)
  have hc : h.choose 1 - g 1 = h.choose 0 - g 0 :=
    Complex.isCoveringMap_exp.const_of_comp (h.choose_spec.1.sub hg)
      (fun s t => Subtype.ext ((hdiff s).trans (hdiff t).symm)) 1 0
  have hi := congrArg Complex.im hc
  simp only [Complex.sub_im] at hi
  linarith

/-- Opposite endpoints force an odd multiple of π. This allows extra
full turns along the path. -/
theorem Opposes.odd_pi {a : I → ℂ} (h : Opposes a) :
    ∃ m : ℤ, increment a = Real.pi + (m : ℝ) * (2 * Real.pi) := by
  obtain ⟨g,hg,ha⟩ := h.exists_log
  have hd : Complex.exp (g 1 - g 0) = Complex.exp (Real.pi * Complex.I) := by
    rw [Complex.exp_sub,ha,ha,h.ends,neg_div,div_self (h.nonzero 0),Complex.exp_pi_mul_I]
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hd
  refine ⟨m,?_⟩
  rw [increment_eq hg ha,← Complex.sub_im,hm]
  simp

theorem Opposes.ne_zero {a : I → ℂ} (h : Opposes a) : increment a ≠ 0 := by
  obtain ⟨g,hg,ha⟩ := h.exists_log
  have hre : (g 1).re = (g 0).re := by
    apply Complex.norm_exp_eq_iff_re_eq.mp
    rw [ha,ha,h.ends,norm_neg]
  intro hi
  rw [increment_eq hg ha] at hi
  have he : g 1 = g 0 := Complex.ext hre (sub_eq_zero.mp hi)
  have hsame : a 1 = a 0 := by rw [← ha,← ha,he]
  exact h.nonzero 0 (neg_eq_self.mp (h.ends.symm.trans hsame))

/-- If the relative error is strictly less than one, the quotient lies
in the right half-plane. Its principal logarithm corrects the two lifts
by equal amounts at their endpoints. -/
theorem Opposes.compare {a b : I → ℂ} (h : Opposes a) (k : Opposes b)
    {d : ℂ} (hd : d ≠ 0) (he : ∀ t, ‖b t - d * a t‖ < ‖d * a t‖) :
    increment b = increment a := by
  obtain ⟨g,hg,ha⟩ := h.exists_log
  let r (t : I) := b t / (d * a t)
  have hn (t) : d * a t ≠ 0 := mul_ne_zero hd (h.nonzero t)
  have hr : Continuous r := k.continuous.div (continuous_const.mul h.continuous) hn
  have hs (t : I) : r t ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    have heq : r t - 1 = (b t - d * a t) / (d * a t) := by
      unfold r
      rw [sub_div,div_self (hn t)]
    rw [Metric.mem_ball,dist_eq_norm,heq,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (hn t))).mpr (he t)
  have hend : r 1 = r 0 := by
    unfold r
    rw [k.ends,h.ends,mul_neg,neg_div_neg_eq]
  let u (t : I) := Complex.log (r t) + (Complex.log d + g t)
  have hu : Continuous u := (hr.clog hs).add (continuous_const.add hg)
  have hub (t : I) : Complex.exp (u t) = b t := by
    unfold u
    rw [Complex.exp_add,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hs t)),
      Complex.exp_log hd,ha]
    exact div_mul_cancel₀ _ (hn t)
  rw [increment_eq hu hub,increment_eq hg ha]
  simp only [u,Complex.add_im,hend]
  ring

/-- Reverse time and exchange the two endpoints of each secant. -/
theorem Opposes.reverse {a : I → ℂ} (h : Opposes a) :
    increment (fun t => -a (σ t)) = -increment a := by
  obtain ⟨g,hg,ha⟩ := h.exists_log
  let u (t : I) := Complex.log (-1) + g (σ t)
  have hu : Continuous u := continuous_const.add (hg.comp unitInterval.continuous_symm)
  have hub (t : I) : Complex.exp (u t) = -a (σ t) := by
    unfold u
    rw [Complex.exp_add,Complex.exp_log (neg_ne_zero.mpr one_ne_zero),ha,neg_one_mul]
  rw [increment_eq (a:=fun t => -a (σ t)) hu hub,increment_eq hg ha]
  simp only [u,unitInterval.symm_zero,unitInterval.symm_one,Complex.add_im]
  ring

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
