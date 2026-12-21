import NonlinearBKNMorphism.Examples.Sections.Torus
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModifiedLattice
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Poincaré factor on the square elliptic curve

The two coordinates are the base and its dual. The correction for a
translation of the dual coordinate makes the multipliers a cocycle.
The logarithm of the modified multiplier gives the local parameter
through the trivial line bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Poincare

open Set Complex Filter Topology Examples
open scoped ContDiff

set_option maxHeartbeats 750000

/-- Factor on the universal cover of the product of the two elliptic curves. -/
def g (c d z w : ℂ) : ℂ :=
  exp (2 * Real.pi * I * c.re * w - 2 * Real.pi * d.im * (z+c))

theorem g_ne (c d z w : ℂ) : g c d z w ≠ 0 := exp_ne_zero _

theorem g_smooth (c d : ℂ) :
    ContDiff ℂ ∞ (fun p : ℂ × ℂ => g c d p.1 p.2) := by
  unfold g
  fun_prop

/-- Only the inner pair of periods contributes to the integral phase. -/
theorem g_comp (c : ℂ) {d c' : ℂ} (d' : ℂ)
    (hd : d ∈ Square.lattice) (hc' : c' ∈ Square.lattice) (z w : ℂ) :
    g c' d' (z+c) (w+d) * g c d z w = g (c+c') (d+d') z w := by
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := (Square.lattice_iff d).mp hd
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := (Square.lattice_iff c').mp hc'
  unfold g
  rw [← Complex.exp_add]
  conv_rhs => rw [← mul_one (exp _),← exp_int_mul_two_pi_mul_I (r*m+s*n),← Complex.exp_add]
  congr 1
  rw [add_re,add_im,ofReal_add,ofReal_add,Int.cast_add,Int.cast_mul,Int.cast_mul,
    ← Complex.ofReal_intCast m,← Complex.ofReal_intCast n,
    ← Complex.ofReal_intCast r,← Complex.ofReal_intCast s,hm,hn,hr,hs]
  conv_lhs =>
    rw [show w+d = w + ((d.re : ℂ) + d.im * I) by rw [Complex.re_add_im],
      show z+c+c' = z+c+((c'.re : ℂ) + c'.im * I) by rw [Complex.re_add_im]]
  conv_rhs =>
    rw [show c+c' = c + ((c'.re : ℂ) + c'.im * I) by rw [Complex.re_add_im]]
  linear_combination 2 * (Real.pi : ℂ) * c'.re * d.im * Complex.I_mul_I

theorem g_add {c d c' d' : ℂ} (_hc : c ∈ Square.lattice) (hd : d ∈ Square.lattice)
    (hc' : c' ∈ Square.lattice) (_hd' : d' ∈ Square.lattice) (z w : ℂ) :
    g c' d' (z+c) (w+d) * g c d z w = g (c+c') (d+d') z w :=
  g_comp c d' hd hc' z w

theorem g_period {c : ℂ} {m : ℤ} (hm : (m : ℝ) = c.re) (z w : ℂ) :
    g c 0 z w = exp (2 * Real.pi * I * w) ^ m := by
  rw [g,← exp_int_mul,← Complex.ofReal_intCast m,hm,zero_im,ofReal_zero]
  congr 1
  ring

theorem g_zero (c z : ℂ) : g c 0 z 0 = 1 := by simp [g]

theorem g_identity (z w : ℂ) : g 0 0 z w = 1 := by simp [g]

/-- The local logarithm parameter of the degree-zero line. -/
def branch (t : ℂ) : ℂ := log (Lattice.a t) / (2 * Real.pi * I)

theorem branch_zero : branch 0 = 0 := by
  simp [branch,Lattice.a,Lattice.plus,Lattice.minus]

theorem branch_regular {t : ℂ} (ht : t ∈ Lattice.domain) (hs : Lattice.a t ∈ slitPlane) :
    ContDiffAt ℂ ∞ branch t := by
  have hp : ContDiff ℂ ∞ Lattice.plus := by unfold Lattice.plus; fun_prop
  have hm : ContDiff ℂ ∞ Lattice.minus := by unfold Lattice.minus; fun_prop
  have ha : ContDiffAt ℂ ∞ Lattice.a t := hp.contDiffAt.div hm.contDiffAt ht.2
  exact ((Complex.contDiffAt_log hs).comp t ha).div_const _

theorem branch_smooth : ContDiffAt ℂ ∞ branch 0 :=
  branch_regular (by simp [Lattice.domain,Lattice.plus,Lattice.minus])
    (by simp [Lattice.a,Lattice.plus,Lattice.minus])

theorem exp_branch {t : ℂ} (ht : t ∈ Lattice.domain) :
    exp (2 * Real.pi * I * branch t) = Lattice.a t := by
  have h : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [branch,mul_div_cancel₀ _ h]
  exact Complex.exp_log (div_ne_zero ht.1 ht.2)

theorem g_branch {c : ℂ} {m : ℤ} {t : ℂ} (hm : (m : ℝ) = c.re)
    (ht : t ∈ Lattice.domain) (z : ℂ) :
    g c 0 z (branch t) = (Lattice.a t) ^ m := by
  rw [g_period hm,exp_branch ht]

theorem g_inverse_branch {c : ℂ} {m : ℤ} {t : ℂ} (hm : (m : ℝ) = c.re)
    (ht : t ∈ Lattice.domain) (z : ℂ) :
    g c 0 z (-branch t) = (Lattice.b t) ^ m := by
  rw [g_period hm,mul_neg,exp_neg,exp_branch ht,Lattice.a,Lattice.b,inv_div]

theorem g_branch_near :
    ∀ᶠ t : ℂ in 𝓝 0, ContDiffAt ℂ ∞ branch t ∧
      ∀ {c : ℂ} {m : ℤ}, (m : ℝ) = c.re → ∀ z,
        g c 0 z (branch t) = (Lattice.a t) ^ m ∧
        g c 0 z (-branch t) = (Lattice.b t) ^ m := by
  have ht : (0 : ℂ) ∈ Lattice.domain := by simp [Lattice.domain,Lattice.plus,Lattice.minus]
  have hs : Lattice.a 0 ∈ slitPlane := by simp [Lattice.a,Lattice.plus,Lattice.minus]
  filter_upwards [Lattice.open_domain.eventually_mem ht,
    (Lattice.holomorphic ht).1.continuousAt.eventually (isOpen_slitPlane.eventually_mem hs)]
    with t hd hh
  exact ⟨branch_regular hd hh,fun hm z => ⟨g_branch hm hd z,g_inverse_branch hm hd z⟩⟩

end NonlinearBKNMorphism.Polarized.Jumping.Poincare
end
