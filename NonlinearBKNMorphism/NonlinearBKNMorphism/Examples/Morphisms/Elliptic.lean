import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Ring

/-!
# A nonconstant periodic map to the projective line

The map used in Example 6.13 is constructed explicitly as the Weierstrass
function in logarithmic coordinates. The standard two affine charts are
used to treat poles. We also check that the derivative is nonzero at
some regular point, using the order of its pole.
-/

noncomputable section

namespace NonlinearBKNMorphism.GraphDegree.Elliptic

open Complex Filter
open scoped Topology

/-- The points of the projective line in the two standard affine charts.
The value none is the point at infinity. -/
abbrev POne := Option ℂ

/-- Affine and reciprocal chart criterion on the complex plane. -/
def HolomorphicAt (f : ℂ → POne) (z : ℂ) : Prop :=
  (∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, f w = some (g w)) ∨
  (∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z,
    f w = if g w = 0 then none else some (g w)⁻¹)

variable (L : PeriodPair)

open Classical in
def ellipticMap (z : ℂ) : POne :=
  if z ∈ L.lattice then none else some (L.weierstrassP z)

theorem ellipticMap_periodic (z t : ℂ) (ht : t ∈ L.lattice) :
    ellipticMap L (z + t) = ellipticMap L z := by
  have h : z + t ∈ L.lattice ↔ z ∈ L.lattice :=
    ⟨fun hz => by simpa using L.lattice.sub_mem hz ht, fun hz => L.lattice.add_mem hz ht⟩
  by_cases hz : z ∈ L.lattice
  · simp [ellipticMap, hz, h.mpr hz]
  · simp [ellipticMap, hz, mt h.mp hz, L.weierstrassP_add_coe z ⟨t,ht⟩]

theorem holomorphic (z : ℂ) : HolomorphicAt (ellipticMap L) z := by
  by_cases hz : z ∈ L.lattice
  · right
    have ho := L.order_weierstrassP z hz
    have hn : 0 < meromorphicOrderAt (L.weierstrassP)⁻¹ z := by
      rw [meromorphicOrderAt_inv, ho, neg_neg]
      norm_num
    have hp : L.weierstrassP z = 0 := L.weierstrassP_coe ⟨z,hz⟩
    refine ⟨(L.weierstrassP)⁻¹, AnalyticAt.of_meromorphicOrderAt_pos hn (by simp [hp]), ?_⟩
    have he := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (L.meromorphic_weierstrassP z)).mp (by rw [ho]; norm_num)
    rw [eventually_nhdsWithin_iff] at he
    filter_upwards [he] with w hw
    by_cases hw' : w ∈ L.lattice
    · have hw0 : L.weierstrassP w = 0 := L.weierstrassP_coe ⟨w,hw'⟩
      simp [ellipticMap, hw', hw0]
    · have hne : w ≠ z := by rintro rfl; contradiction
      simp [ellipticMap, hw', hw hne]
  · left
    refine ⟨L.weierstrassP, L.analyticOnNhd_weierstrassP z hz, ?_⟩
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    simp [ellipticMap, show w ∉ L.lattice from hw]

theorem regular_noncritical :
    ∃ w : ℂ, w ∉ L.lattice ∧ deriv L.weierstrassP w ≠ 0 := by
  have h := meromorphicOrderAt_deriv_eq_sub_one (f := L.weierstrassP) (x := 0)
    (n := -2) (by norm_num)
    (by simpa using L.order_weierstrassP 0 (L.lattice.zero_mem))
  by_contra! hc
  have hzero : deriv L.weierstrassP = (fun _ => 0) := by
    funext w
    by_cases hw : w ∈ L.lattice
    · rw [L.deriv_weierstrassP]
      exact L.derivWeierstrassP_coe ⟨w,hw⟩
    · exact hc w hw
  have htop : meromorphicOrderAt (fun _ : ℂ => (0 : ℂ)) 0 = ⊤ := by
    simp [meromorphicOrderAt_const]
  rw [hzero, htop] at h
  exact WithTop.coe_ne_top h.symm

/-- Logarithms of the multipliers q and exp(2πi). -/
def periods (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1) : PeriodPair where
  ω₁ := Real.log q
  ω₂ := 2 * Real.pi * I
  indep := by
    rw [linearIndependent_fin2]
    constructor
    · change (2 : ℂ) * Real.pi * I ≠ 0
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    · intro a h
      change a • ((2 : ℂ) * Real.pi * I) = (Real.log q : ℂ) at h
      have hx := congrArg Complex.re h
      simp at hx
      exact (Real.log_neg h₀ h₁).ne hx.symm

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)

def onPunctured (z : ℂ) : POne := ellipticMap (periods q h₀ h₁) (Complex.log z)

theorem onPunctured_exp (w : ℂ) :
    onPunctured q h₀ h₁ (Complex.exp w) = ellipticMap (periods q h₀ h₁) w := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero w))
  unfold onPunctured
  rw [hm]
  apply ellipticMap_periodic
  exact PeriodPair.mem_lattice.mpr ⟨0,m, by simp [periods]⟩

theorem onPunctured_q (z : ℂ) (hz : z ≠ 0) :
    onPunctured q h₀ h₁ (q * z) = onPunctured q h₀ h₁ z := by
  have he : Complex.exp (Complex.log z + (Real.log q : ℂ)) = q * z := by
    rw [Complex.exp_add, Complex.exp_log hz, ← Complex.ofReal_exp, Real.exp_log h₀, mul_comm]
  rw [← he, onPunctured_exp]
  exact ellipticMap_periodic _ _ _ (periods q h₀ h₁).ω₁_mem_lattice


/-- A local inverse of the exponential centered over w, avoiding the
branch cut of the principal logarithm at the original point. -/
def branch (w z : ℂ) : ℂ := w + Complex.log (z / Complex.exp w)

theorem branch_exp (w : ℂ) : branch w (Complex.exp w) = w := by
  simp [branch, Complex.exp_ne_zero]

theorem branch_deriv (w : ℂ) :
    HasDerivAt (branch w) (Complex.exp w)⁻¹ (Complex.exp w) := by
  have h : Complex.exp w / Complex.exp w ∈ slitPlane := by
    simp [Complex.exp_ne_zero]
  have hd := ((hasDerivAt_log h).comp (h := fun x => x / Complex.exp w) (Complex.exp w)
    ((hasDerivAt_id' (Complex.exp w)).div_const (Complex.exp w))).const_add w
  unfold branch
  simpa [Function.comp_def, Complex.exp_ne_zero] using hd

theorem onPunctured_branch (w z : ℂ) (hz : z ≠ 0) :
    onPunctured q h₀ h₁ z = ellipticMap (periods q h₀ h₁) (branch w z) := by
  rw [← onPunctured_exp, branch, Complex.exp_add,
    Complex.exp_log (div_ne_zero hz (Complex.exp_ne_zero w)),
    mul_div_cancel₀ _ (Complex.exp_ne_zero w)]

theorem holomorphic_onPunctured (z : ℂ) (hz : z ≠ 0) :
    HolomorphicAt (onPunctured q h₀ h₁) z := by
  let w := Complex.log z
  have hzw : Complex.exp w = z := Complex.exp_log hz
  have hb : AnalyticAt ℂ (branch w) z := by
    unfold branch
    exact analyticAt_const.add ((analyticAt_id.div_const).clog
      (by simp [hzw, hz]))
  have he : ∀ᶠ t in 𝓝 z,
      onPunctured q h₀ h₁ t = ellipticMap (periods q h₀ h₁) (branch w t) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with t ht using onPunctured_branch q h₀ h₁ w t ht
  rcases holomorphic (periods q h₀ h₁) (branch w z) with ⟨g,hg,h⟩ | ⟨g,hg,h⟩
  · left
    refine ⟨g ∘ branch w, hg.comp hb, ?_⟩
    filter_upwards [he, hb.continuousAt.eventually h] with t ht ht' using ht.trans ht'
  · right
    refine ⟨g ∘ branch w, hg.comp hb, ?_⟩
    filter_upwards [he, hb.continuousAt.eventually h] with t ht ht' using ht.trans ht'

/-- The affine Higgs vector at z is -(log q) z / 2. Its pushforward
cannot vanish identically. -/
theorem nonzero_higgs_defect :
    ∃ (z : ℂ) (g : ℂ → ℂ), z ≠ 0 ∧
      (∀ᶠ t in 𝓝 z, onPunctured q h₀ h₁ t = some (g t)) ∧
      DifferentiableAt ℂ g z ∧ deriv g z * (-(Real.log q : ℂ) / 2 * z) ≠ 0 := by
  let L := periods q h₀ h₁
  obtain ⟨w, hw, hd⟩ := regular_noncritical L
  have hb := branch_deriv w
  have ha : AnalyticAt ℂ L.weierstrassP (branch w (Complex.exp w)) := by
    rw [branch_exp]
    exact L.analyticOnNhd_weierstrassP w hw
  have hg := ha.differentiableAt.hasDerivAt.comp (Complex.exp w) hb
  refine ⟨Complex.exp w, L.weierstrassP ∘ branch w, Complex.exp_ne_zero w, ?_,
    hg.differentiableAt, ?_⟩
  · have hn : ∀ᶠ t in 𝓝 (Complex.exp w), branch w t ∉ L.lattice :=
      hb.continuousAt.eventually (L.isClosed_lattice.isOpen_compl.eventually_mem
        (by simpa [branch_exp] using hw))
    filter_upwards [hn, isOpen_ne.mem_nhds (Complex.exp_ne_zero w)] with t ht ht'
    rw [onPunctured_branch q h₀ h₁ w t ht']
    exact ite_eq_right ht
  · rw [hg.deriv, branch_exp]
    have hq := ofReal_ne_zero.mpr (Real.log_neg h₀ h₁).ne
    exact mul_ne_zero (mul_ne_zero hd (inv_ne_zero (Complex.exp_ne_zero _)))
      (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hq) two_ne_zero) (Complex.exp_ne_zero _))

end NonlinearBKNMorphism.GraphDegree.Elliptic
