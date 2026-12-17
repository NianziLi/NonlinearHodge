import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultOperator
import ComplexFiberBundle.Geometry.HodgeVariation.DolbeaultDifferenceOfLifts

/-
Li–Sheng, arXiv:2602.13838v3, Holomorphic connections, Example 3.4
(ex:flat_real_nonholomorphic_connection).

The open product has a single global adapted chart. We use the project's
real splittings, split complexification and Dolbeault quotient in this
chart. Joint real smoothness gives the regularity of the splitting.
The curvature calculation uses arbitrary fixed real base velocities.
The vertical coefficient of the induced almost connection is tested for
complex differentiability both on the fibers and on the total space.

This is the counterexample in Section 3. The construction of moduli
spaces for arbitrary curve families and the nonabelian Hodge comparison
required by Theorem 6.32 remain separate geometric problems.
-/

noncomputable section

open Filter
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open scoped ContDiff Topology ComplexConjugate

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.HolomorphicConnections.Example34

abbrev Plane := ℂ × ℂ

def disk : Set ℂ := {s | ‖s‖ < 1}

def X : Set Plane := {x | x.1 ∈ disk}

def f (x : Plane) : ℂ := x.1

def df : Plane →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ

def den (s : ℂ) : ℂ := 1 - s * conj s

def phi (x : Plane) : Plane := (x.1, x.2 + x.1 * conj x.2)

def psi (x : Plane) : Plane :=
  (x.1, (x.2 - x.1 * conj x.2) / den x.1)

def A (x : Plane) : ℂ :=
  (conj x.2 - conj x.1 * x.2) / den x.1

private theorem disk_open : IsOpen disk := by
  unfold disk
  exact isOpen_lt continuous_norm continuous_const

private theorem X_open : IsOpen X :=
  disk_open.preimage (continuous_fst : Continuous (fun x : Plane => x.1))

private theorem zero_mem : (0 : ℂ) ∈ disk := by
  change ‖(0 : ℂ)‖ < 1
  rw [norm_zero]
  exact zero_lt_one

private theorem den_formula (s : ℂ) :
    den s = ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) := by
  unfold den
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_sub, Complex.ofReal_one]

private theorem den_ne (s : ℂ) (hs : s ∈ disk) : den s ≠ 0 := by
  change ‖s‖ < 1 at hs
  have hle := mul_le_mul_of_nonneg_right hs.le (norm_nonneg s)
  rw [one_mul] at hle
  have hpos : 0 < 1 - ‖s‖ ^ 2 := by
    apply sub_pos.mpr
    rw [pow_two]
    exact lt_of_le_of_lt hle hs
  rw [den_formula]
  intro h
  exact hpos.ne' (Complex.ofReal_eq_zero.mp h)

private theorem den_conj (s : ℂ) : conj (den s) = den s := by
  rw [den_formula, Complex.conj_ofReal]

private theorem conj_psi (x : Plane) : conj (psi x).2 = A x := by
  change conj ((x.2 - x.1 * conj x.2) / den x.1) =
    (conj x.2 - conj x.1 * x.2) / den x.1
  rw [map_div₀, map_sub, map_mul,
    show conj (conj x.2) = x.2 by simp, den_conj]

private theorem psi_phi (x : Plane) (hx : x ∈ X) : psi (phi x) = x := by
  apply Prod.ext
  · rfl
  · change (x.2 + x.1 * conj x.2 - x.1 * conj (x.2 + x.1 * conj x.2)) /
      den x.1 = x.2
    rw [map_add, map_mul, show conj (conj x.2) = x.2 by simp]
    apply (div_eq_iff (den_ne x.1 hx)).mpr
    unfold den
    ring

private theorem phi_psi (x : Plane) (hx : x ∈ X) : phi (psi x) = x := by
  apply Prod.ext
  · rfl
  · change (x.2 - x.1 * conj x.2) / den x.1 +
      x.1 * conj (psi x).2 = x.2
    rw [conj_psi]
    unfold A
    rw [← mul_div_assoc, ← add_div]
    apply (div_eq_iff (den_ne x.1 hx)).mpr
    unfold den
    ring

private theorem A_phi (x : Plane) (hx : x ∈ X) : A (phi x) = conj x.2 := by
  rw [← conj_psi, psi_phi x hx]

/- On each fiber A is a real-linear function. Its continuous linear map
also gives its exact real Fréchet derivative. -/
private def fiberLinear (s : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := A (s, z)
  map_add' := by
    intro z w
    change A (s, z + w) = A (s, z) + A (s, w)
    simp only [A, map_add, div_eq_mul_inv]
    ring
  map_smul' := by
    intro r z
    change A (s, r • z) = r • A (s, z)
    have hr (t : ℂ) : r • t = (r : ℂ) * t :=
      (IsScalarTower.algebraMap_smul ℂ r t).symm
    rw [hr z, hr (A (s, z))]
    simp only [A, map_mul, Complex.conj_ofReal, div_eq_mul_inv]
    ring

private theorem conj_smooth : ContDiff ℝ ∞ (fun z : ℂ => conj z) := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => A (0, z)) :=
    (LinearMap.toContinuousLinearMap (fiberLinear 0)).contDiff
  simpa [A, den] using h

private theorem fst_smooth : ContDiff ℝ ∞ (fun x : Plane => x.1) :=
  contDiff_fst

private theorem snd_smooth : ContDiff ℝ ∞ (fun x : Plane => x.2) :=
  contDiff_snd

private theorem den_smooth : ContDiff ℝ ∞ (fun x : Plane => den x.1) := by
  have h : ContDiff ℝ ∞ (fun _ : Plane => (1 : ℂ)) := contDiff_const
  exact h.sub (fst_smooth.mul (conj_smooth.comp fst_smooth))

/- The denominator is real. Take its reciprocal in the real scalar
field and then apply the continuous real-linear inclusion into ℂ. -/
private theorem inv_den_smooth (x : Plane) (hx : x ∈ X) :
    ContDiffAt ℝ ∞ (fun y : Plane => (den y.1)⁻¹) x := by
  let d : Plane → ℝ := fun y => (den y.1).re
  have hd (y : Plane) : (d y : ℂ) = den y.1 := by
    change (((den y.1).re : ℝ) : ℂ) = den y.1
    rw [den_formula, Complex.ofReal_re]
  have hne : d x ≠ 0 := by
    intro hz
    apply den_ne x.1 hx
    rw [← hd x, hz, Complex.ofReal_zero]
  have hr : ContDiffAt ℝ ∞ d x :=
    (Complex.reCLM.contDiff.comp den_smooth).contDiffAt
  have h1 : ContDiff ℝ ∞ (fun _ : Plane => (1 : ℝ)) := contDiff_const
  have hq : ContDiffAt ℝ ∞ (fun y : Plane => (1 : ℝ) / d y) x :=
    h1.contDiffAt.div hr hne
  have hc : ContDiffAt ℝ ∞ (fun y : Plane => ((1 / d y : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hq
  simpa only [one_div, Complex.ofReal_inv, hd] using hc

private theorem div_den_smooth {g : Plane → ℂ} (hg : ContDiff ℝ ∞ g)
    (x : Plane) (hx : x ∈ X) :
    ContDiffAt ℝ ∞ (fun y : Plane => g y / den y.1) x := by
  simp only [div_eq_mul_inv]
  exact hg.contDiffAt.mul (inv_den_smooth x hx)

private theorem phi_smooth : ContDiff ℝ ∞ phi := by
  exact fst_smooth.prodMk
    (snd_smooth.add (fst_smooth.mul (conj_smooth.comp snd_smooth)))

private theorem psi_smooth : ContDiffOn ℝ ∞ psi X := by
  have hn : ContDiff ℝ ∞ (fun x : Plane => x.2 - x.1 * conj x.2) :=
    snd_smooth.sub (fst_smooth.mul (conj_smooth.comp snd_smooth))
  intro x hx
  have h : ContDiffAt ℝ ∞
      (fun y : Plane => (y.2 - y.1 * conj y.2) / den y.1) x :=
    div_den_smooth hn x hx
  exact (fst_smooth.contDiffAt.prodMk h).contDiffWithinAt

private theorem A_smooth (x : Plane) (hx : x ∈ X) : ContDiffAt ℝ ∞ A x := by
  have hn : ContDiff ℝ ∞ (fun y : Plane => conj y.2 - conj y.1 * y.2) :=
    (conj_smooth.comp snd_smooth).sub ((conj_smooth.comp fst_smooth).mul snd_smooth)
  exact div_den_smooth hn x hx

/- The graph of the horizontal velocity is complex linear in that
velocity. We restrict scalars to obtain the real horizontal splitting. -/
def graph (a : ℂ) : ℂ →ₗ[ℂ] Plane where
  toFun v := (v, v * a)
  map_add' := by
    intro u v
    change (u + v, (u + v) * a) = (u + v, u * a + v * a)
    rw [add_mul]
  map_smul' := by
    intro c v
    change (c * v, c * v * a) = (c * v, c * (v * a))
    rw [mul_assoc]

def lift (x : Plane) : RealLift df :=
  ⟨LinearMap.restrictScalars ℝ (graph (A x)), fun _ => rfl⟩

def H (v : ℂ) (x : Plane) : Plane := (lift x).val v

private theorem lift_smooth :
    ContDiffOn ℝ ∞ (fun q : Plane × ℂ => (lift q.1).val q.2)
      {q | q.1 ∈ X} := by
  intro q hq
  have ha : ContDiffAt ℝ ∞ (fun t : Plane × ℂ => A t.1) q :=
    (A_smooth q.1 hq).comp q contDiff_fst.contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun t : Plane × ℂ => t.2) q :=
    contDiff_snd.contDiffAt
  exact (hv.prodMk (hv.mul ha)).contDiffWithinAt

private theorem H_diff (x : Plane) (hx : x ∈ X) (v : ℂ) :
    DifferentiableAt ℝ (H v) x := by
  have hv : ContDiff ℝ ∞ (fun _ : Plane => v) := contDiff_const
  have h : ContDiffAt ℝ ∞ (H v) x :=
    hv.contDiffAt.prodMk (hv.contDiffAt.mul (A_smooth x hx))
  exact h.differentiableAt (by simp)

private theorem projects (x : Plane) (v : ℂ) : fderiv ℝ f x (H v x) = v := by
  have h : HasFDerivAt f
      (LinearMap.toContinuousLinearMap (LinearMap.restrictScalars ℝ df)) x :=
    (LinearMap.toContinuousLinearMap (LinearMap.restrictScalars ℝ df)).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv (H v x)

private def slope (a : ℂ) : ℂ →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap (LinearMap.restrictScalars ℝ (graph a))

private theorem affine_derivative (a b s : ℂ) :
    HasFDerivAt (fun t : ℂ => (t, b + t * a)) (slope a) s := by
  have e : (fun t : ℂ => (t, b + t * a)) =
      (fun t : ℂ => ((0, b) : Plane) + slope a t) := by
    funext t
    change (t, b + t * a) = ((0 : ℂ) + t, b + t * a)
    rw [zero_add]
  rw [e]
  have h : HasFDerivAt (fun t : ℂ => slope a t) (slope a) s :=
    (slope a).hasFDerivAt
  exact h.const_add ((0, b) : Plane)

/- Differentiating the image of a product horizontal slice computes the
pushforward of its velocity (v,0). -/
private theorem push (x : Plane) (hx : x ∈ X) (v : ℂ) :
    fderiv ℝ phi x (v, 0) = H v (phi x) := by
  rcases x with ⟨s, w⟩
  have hphi : DifferentiableAt ℝ phi (s, w) :=
    phi_smooth.differentiable (by simp) (s, w)
  have hi : HasFDerivAt (fun t : ℂ => (t, w)) (slope 0) s := by
    simpa only [mul_zero, add_zero] using affine_derivative 0 w s
  have hd : HasFDerivAt (phi ∘ (fun t : ℂ => (t, w))) (slope (conj w)) s :=
    affine_derivative (conj w) w s
  have he := (hphi.hasFDerivAt.comp s hi).unique hd
  have ev := DFunLike.congr_fun he v
  change fderiv ℝ phi (s, w) (v, v * 0) = (v, v * conj w) at ev
  rw [mul_zero] at ev
  change fderiv ℝ phi (s, w) (v, 0) = (v, v * A (phi (s, w)))
  rw [A_phi (s, w) hx]
  exact ev

/- Along the image of a fixed-w slice the horizontal field H v has the
fixed value (v,v*conj w). The chain rule gives its horizontal derivative. -/
private theorem parallel_image (x : Plane) (hx : x ∈ X) (u v : ℂ) :
    fderiv ℝ (H v) (phi x) (H u (phi x)) = 0 := by
  rcases x with ⟨s, w⟩
  have hs : s ∈ disk := hx
  have he : (H v ∘ (fun t : ℂ => phi (t, w))) =ᶠ[𝓝 s]
      (fun _ : ℂ => (v, v * conj w)) := by
    filter_upwards [disk_open.mem_nhds hs] with t ht
    change (v, v * A (phi (t, w))) = (v, v * conj w)
    rw [A_phi (t, w) ht]
  have hc : HasFDerivAt (fun _ : ℂ => (v, v * conj w))
      (0 : ℂ →L[ℝ] Plane) s := by
    apply hasFDerivAt_const
  have hz : HasFDerivAt (H v ∘ (fun t : ℂ => phi (t, w)))
      (0 : ℂ →L[ℝ] Plane) s := hc.congr_of_eventuallyEq he
  have hd : HasFDerivAt (fun t : ℂ => phi (t, w)) (slope (conj w)) s :=
    affine_derivative (conj w) w s
  have hf := (H_diff (phi (s, w)) hx v).hasFDerivAt
  have ev := DFunLike.congr_fun ((hf.comp s hd).unique hz) u
  change fderiv ℝ (H v) (phi (s, w)) (u, u * conj w) = (0 : Plane) at ev
  change fderiv ℝ (H v) (phi (s, w)) (u, u * A (phi (s, w))) = 0
  rw [A_phi (s, w) hx]
  exact ev

private theorem horizontal_derivative (x : Plane) (hx : x ∈ X) (u v : ℂ) :
    fderiv ℝ (H v) x (H u x) = 0 := by
  have h := parallel_image (psi x) hx u v
  rw [phi_psi x hx] at h
  exact h

/- Recover the two pure summands from real tangent vectors in the
project's split complexification. -/
private theorem isolate_first {E : Type*} [AddCommGroup E] [Module ℂ E] (v : E) :
    (2 : ℂ)⁻¹ • (realVector v - Complex.I • realVector (Complex.I • v)) =
      (v, 0) := by
  apply Prod.ext
  · change (2 : ℂ)⁻¹ • (v - Complex.I • (Complex.I • v)) = v
    rw [smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, ← two_smul ℂ v, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  · change (2 : ℂ)⁻¹ • (toConj v - Complex.I • toConj (Complex.I • v)) = 0
    rw [toConj_smul, Complex.conj_I, smul_smul Complex.I (-Complex.I),
      mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_self, smul_zero]

private theorem remove_first {E : Type*} [AddCommGroup E] (v : E) :
    realVector v - (v, 0) = (0, toConj v) := by
  change (v - v, toConj v - 0) = (0, toConj v)
  rw [sub_self, sub_zero]

private theorem complex10 (x : Plane) (v : ℂ) :
    (complexify (lift x)).val (v, 0) = ((lift x).val v, 0) := by
  have hi : (lift x).val (Complex.I • v) = Complex.I • (lift x).val v :=
    (graph (A x)).map_smul Complex.I v
  rw [← isolate_first v, map_smul, map_sub, map_smul, complexify_real,
    complexify_real, hi, isolate_first]

private theorem complex01 (x : Plane) (v : ℂ) :
    (complexify (lift x)).val (0, toConj v) = (0, toConj ((lift x).val v)) := by
  rw [← remove_first v, map_sub, complexify_real, complex10, remove_first]

private theorem lift_one (x : Plane) : (lift x).val 1 = ((1, A x) : Plane) := by
  change ((1 : ℂ), 1 * A x) = (1, A x)
  rw [one_mul]

private theorem unit10 (x : Plane) :
    (complexify (lift x)).val (1, 0) = ((1, A x), 0) := by
  rw [complex10, lift_one]

private theorem unit01 (x : Plane) :
    (complexify (lift x)).val (0, toConj (1 : ℂ)) =
      (0, toConj ((1, 0) : Plane) + conj (A x) • toConj ((0, 1) : Plane)) := by
  rw [complex01, lift_one]
  have h : ((1, A x) : Plane) = ((1, 0) : Plane) + A x • ((0, 1) : Plane) := by
    change ((1 : ℂ), A x) = (1 + A x * 0, 0 + A x * 1)
    simp
  rw [h]
  change ((0 : Plane), toConj ((1, 0) : Plane) +
    toConj (A x • ((0, 1) : Plane))) = _
  rw [toConj_smul]

/- The quotient forgets precisely the conjugate vertical component. -/
private theorem canonical (x : Plane) :
    dbarPart (complexify (lift x)) = canonicalDolbeault df := by
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  apply Prod.ext
  · change ((complexify (lift x)).val (0, w)).1 = (0 : Plane)
    exact congrArg Prod.fst (complex01 x (ofConj w))
  · exact (dbarPart (complexify (lift x))).property.2 w

/-- The vertical coefficient of the actual induced (1,0)-splitting. -/
def inducedCoefficient (x : Plane) : ℂ :=
  ((almostPart (complexify (lift x))).val 1).2

private theorem induced_eq : inducedCoefficient = A := by
  funext x
  exact congrArg (fun t : SplitComplexification Plane => t.1.2) (unit10 x)

/-- The Wirtinger derivative ∂/∂z̄ in the standard fiber coordinate. -/
def dbarZ (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I) / 2

private theorem fiber_dbar (s z : ℂ) :
    dbarZ (fun w => A (s, w)) z = (den s)⁻¹ := by
  have hd : HasFDerivAt (fun w => A (s, w))
      (LinearMap.toContinuousLinearMap (fiberLinear s)) z :=
    (LinearMap.toContinuousLinearMap (fiberLinear s)).hasFDerivAt
  unfold dbarZ
  rw [hd.fderiv]
  change (A (s, 1) + Complex.I * A (s, Complex.I)) / 2 = (den s)⁻¹
  have hn : (1 : ℂ) - conj s * 1 +
      Complex.I * (-Complex.I - conj s * Complex.I) = 2 := by
    calc
      _ = 1 - conj s - (1 + conj s) * (Complex.I * Complex.I) := by ring
      _ = 2 := by
        rw [Complex.I_mul_I]
        ring
  simp only [A, map_one, Complex.conj_I]
  rw [← mul_div_assoc, ← add_div, hn]
  apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  rw [div_eq_mul_inv, mul_comm]

private theorem holomorphic_dbar_zero {g : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ g z) : dbarZ g z = 0 := by
  have hd : HasFDerivAt g ((fderiv ℂ g z).restrictScalars ℝ) z :=
    h.hasFDerivAt.restrictScalars ℝ
  have hi : fderiv ℂ g z Complex.I = Complex.I * fderiv ℂ g z 1 := by
    simpa only [smul_eq_mul, mul_one] using
      (fderiv ℂ g z).map_smul Complex.I (1 : ℂ)
  unfold dbarZ
  rw [hd.fderiv]
  change (fderiv ℂ g z 1 + Complex.I * fderiv ℂ g z Complex.I) / 2 = 0
  rw [hi, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

private theorem fiber_failure (s z : ℂ) (hs : s ∈ disk) :
    ¬ DifferentiableAt ℂ (fun w => A (s, w)) z := by
  intro h
  exact (inv_ne_zero (den_ne s hs))
    ((fiber_dbar s z).symm.trans (holomorphic_dbar_zero h))

private theorem joint_failure (x : Plane) (hx : x ∈ X) :
    ¬ DifferentiableAt ℂ A x := by
  rcases x with ⟨s, z⟩
  intro h
  have hc : DifferentiableAt ℂ (fun _ : ℂ => s) z := by
    apply differentiableAt_const
  have hi : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
  have he : DifferentiableAt ℂ (fun w : ℂ => (s, w)) z := hc.prodMk hi
  exact fiber_failure s z hx (h.comp z he)

/-- Example 3.4. The two smooth inverse maps preserve the projection.
The pushforward is a smooth right inverse to the real differential.
Its bracket on all pairs of horizontal lifts of fixed base velocities
vanishes, which is the zero-curvature condition in this product chart.
Its conjugate lift induces the canonical Dolbeault operator, whereas
its (1,0) coefficient fails complex differentiability on every fiber
and at every point of the total space. -/
theorem flatRealNonholomorphicConnection :
    IsOpen disk ∧ IsOpen X ∧
    (∀ x ∈ X, f x ∈ disk ∧
      HasFDerivAt f (LinearMap.toContinuousLinearMap df) x) ∧
    (∀ s ∈ disk, ∃ x ∈ X, f x = s) ∧
    (∀ s : ℂ, den s = ((1 - ‖s‖ ^ 2 : ℝ) : ℂ)) ∧
    ContDiffOn ℝ ∞ phi X ∧ ContDiffOn ℝ ∞ psi X ∧
    (∀ x ∈ X, phi x ∈ X ∧ psi x ∈ X ∧
      f (phi x) = f x ∧ f (psi x) = f x ∧
      psi (phi x) = x ∧ phi (psi x) = x) ∧
    ContDiffOn ℝ ∞ (fun q : Plane × ℂ => (lift q.1).val q.2)
      {q | q.1 ∈ X} ∧
    (∀ x ∈ X, ∀ v : ℂ, H v x = (v, v * A x) ∧
      fderiv ℝ f x (H v x) = v ∧
      fderiv ℝ phi x (v, 0) = H v (phi x)) ∧
    (∀ x ∈ X, ∀ u v : ℂ,
      fderiv ℝ (H v) x (H u x) - fderiv ℝ (H u) x (H v x) = 0) ∧
    (∀ x ∈ X,
      (complexify (lift x)).val (1, 0) = ((1, A x), 0) ∧
      (complexify (lift x)).val (0, toConj (1 : ℂ)) =
        (0, toConj ((1, 0) : Plane) + conj (A x) • toConj ((0, 1) : Plane)) ∧
      dbarPart (complexify (lift x)) = canonicalDolbeault df) ∧
    inducedCoefficient = A ∧
    (∀ x ∈ X,
      dbarZ (fun z => inducedCoefficient (x.1, z)) x.2 = (den x.1)⁻¹ ∧
      (den x.1)⁻¹ ≠ 0 ∧
      ¬ DifferentiableAt ℂ (fun z => inducedCoefficient (x.1, z)) x.2 ∧
      ¬ DifferentiableAt ℂ inducedCoefficient x) ∧
    (¬ ∀ s ∈ disk, Differentiable ℂ (fun z => inducedCoefficient (s, z))) ∧
    ¬ DifferentiableOn ℂ inducedCoefficient X := by
  rw [induced_eq]
  refine ⟨disk_open, X_open,
    fun x hx => ⟨hx, (LinearMap.toContinuousLinearMap df).hasFDerivAt⟩,
    fun s hs => ⟨(s, 0), hs, rfl⟩,
    den_formula, phi_smooth.contDiffOn, psi_smooth,
    fun x hx => ⟨hx, hx, rfl, rfl, psi_phi x hx, phi_psi x hx⟩,
    lift_smooth,
    fun x hx v => ⟨rfl, projects x v, push x hx v⟩,
    ?_, fun x _ => ⟨unit10 x, unit01 x, canonical x⟩,
    rfl,
    fun x hx => ⟨fiber_dbar x.1 x.2, inv_ne_zero (den_ne x.1 hx),
      fiber_failure x.1 x.2 hx, joint_failure x hx⟩,
    ?_, ?_⟩
  · intro x hx u v
    rw [horizontal_derivative x hx u v, horizontal_derivative x hx v u, sub_self]
  · intro h
    exact fiber_failure 0 0 zero_mem (h 0 zero_mem 0)
  · intro h
    have hx : ((0, 0) : Plane) ∈ X := zero_mem
    exact joint_failure (0, 0) hx
      ((h (0, 0) hx).differentiableAt (X_open.mem_nhds hx))

end NzLean.HolomorphicConnections.Example34

end