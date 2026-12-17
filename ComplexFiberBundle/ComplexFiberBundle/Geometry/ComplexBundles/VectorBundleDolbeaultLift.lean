import ComplexFiberBundle.Geometry.HolomorphicConnections.ComplexConnections
import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonReduction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section

open scoped ContDiff BigOperators
open Complex (I)
open TopologicalSpace
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.SimpsonReduction (plus minus)

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.BundleLift

/-!
Li–Sheng, arXiv:2602.13838v3, §2, Curvature classes, Example 2.17
(ex:vb_conn_dbar), source line 656.

We use the atlas presentation of a smooth complex vector bundle. A connection
is given by its smooth endomorphism-valued real one-forms with their usual
change-of-frame law. The tangent spaces are represented by compatible tangent
coordinates in all the frames at the point. The complexification and the two
projections of a real-linear map use the conventions of ComplexConnections
and SimpsonReduction. The second slot of SplitComplexification has the
conjugate scalar action. Its numerical coordinates in a barred basis are
therefore conjugates of the underlying unbarred coordinates.

The parent here is Example 2.17. This calculation does not supply the
arbitrary curve-family moduli geometry or the nonabelian Hodge comparison
still needed for Theorem 1.16 = 6.32.
-/

universe u v w

section Complexification

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [Module ℂ U]
  [IsScalarTower ℝ ℂ U] [AddCommGroup W] [Module ℝ W] [Module ℂ W]
  [IsScalarTower ℝ ℂ W]

private theorem castAct (r : ℝ) (x : U) : (r : ℂ) • x = r • x := by
  have h : r • (1 : ℂ) = (r : ℂ) := by
    rw [Algebra.smul_def, mul_one] <;> rfl
  rw [← h, smul_assoc, one_smul]

private theorem commIR (r : ℝ) (x : U) : I • r • x = r • I • x := by
  rw [← castAct r x, ← castAct r (I • x), smul_comm I (r : ℂ)]

private theorem scalarSum (c : ℂ) (x : U) :
    c • x = c.re • x + c.im • I • x := by
  calc
    c • x = ((c.re : ℂ) + (c.im : ℂ) * I) • x := by rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul, castAct, castAct]

private theorem halfTwice (x : U) : (1 / 2 : ℝ) • (x + x) = x := by
  rw [← two_smul ℝ, smul_smul]
  norm_num

private def rot (D : Type*) [AddCommGroup D] [Module ℝ D] [Module ℂ D]
    [IsScalarTower ℝ ℂ D] : D →ₗ[ℝ] D where
  toFun x := I • x
  map_add' x y := smul_add I x y
  map_smul' r x := commIR r x

def posR (f : U →ₗ[ℝ] W) : U →ₗ[ℝ] W :=
  (1 / 2 : ℝ) • (f - (rot W).comp (f.comp (rot U)))

def negR (f : U →ₗ[ℝ] W) : U →ₗ[ℝ] W :=
  (1 / 2 : ℝ) • (f + (rot W).comp (f.comp (rot U)))

private theorem posI (f : U →ₗ[ℝ] W) (x : U) :
    posR f (I • x) = I • posR f x := by
  change (1 / 2 : ℝ) • (f (I • x) - I • f (I • I • x)) =
    I • (1 / 2 : ℝ) • (f x - I • f (I • x))
  rw [commIR, smul_sub I]
  simp only [smul_smul I I, Complex.I_mul_I, neg_one_smul, map_neg,
    smul_neg, sub_neg_eq_add, add_comm]

private theorem negI (f : U →ₗ[ℝ] W) (x : U) :
    negR f (I • x) = -(I • negR f x) := by
  change (1 / 2 : ℝ) • (f (I • x) + I • f (I • I • x)) =
    -(I • (1 / 2 : ℝ) • (f x + I • f (I • x)))
  rw [commIR, smul_add I, ← smul_neg (1 / 2 : ℝ)]
  apply congrArg (fun a : W => (1 / 2 : ℝ) • a)
  simp only [smul_smul I I, Complex.I_mul_I, neg_one_smul, map_neg, smul_neg]
  abel

private theorem negScalar (f : U →ₗ[ℝ] W) (c : ℂ) (x : U) :
    negR f (c • x) = starRingEnd ℂ c • negR f x := by
  rw [scalarSum c x, map_add, map_smul, map_smul, negI,
    scalarSum (starRingEnd ℂ c) (negR f x)]
  change c.re • negR f x + c.im • (-(I • negR f x)) =
    c.re • negR f x + (-c.im) • I • negR f x
  rw [neg_smul, smul_neg]

def posC (f : U →ₗ[ℝ] W) : U →ₗ[ℂ] W where
  toFun := posR f
  map_add' := (posR f).map_add
  map_smul' c x := by
    change posR f (c • x) = c • posR f x
    rw [scalarSum c x, map_add, map_smul, map_smul, posI]
    exact (scalarSum c (posR f x)).symm

def negC (f : U →ₗ[ℝ] W) : Conj U →ₗ[ℂ] W where
  toFun x := negR f (ofConj x)
  map_add' x y := (negR f).map_add (ofConj x) (ofConj y)
  map_smul' c x := by
    change negR f (ofConj (c • x)) = c • negR f (ofConj x)
    rw [ofConj_smul, negScalar]
    simp only [starRingEnd_apply, star_star]

def negBar (f : U →ₗ[ℝ] W) : U →ₗ[ℂ] Conj W where
  toFun x := toConj (negR f x)
  map_add' x y := congrArg (fun a : W => toConj a) ((negR f).map_add x y)
  map_smul' c x := by
    change toConj (negR f (c • x)) = c • toConj (negR f x)
    rw [negScalar, toConj_smul]
    simp only [starRingEnd_apply, star_star]

theorem parts (f : U →ₗ[ℝ] W) (x : U) : plus f x + minus f x = f x := by
  have h (a b : W) : (a - b) + (a + b) = a + a := by abel
  unfold plus minus
  rw [← smul_add, h, halfTwice]

def diagonal {D : Type*} (x : D) : SplitComplexification D := (x, toConj x)

/-- The complex-linear extension of an arbitrary real-linear map. -/
def cpx (f : U →ₗ[ℝ] W) : SplitComplexification U →ₗ[ℂ] SplitComplexification W :=
  ((posC f).prod (negBar f)).coprod ((negC f).prod (conjMap (posC f)))

theorem cpx_left (f : U →ₗ[ℝ] W) (x : U) :
    cpx f (x, 0) = (plus f x, toConj (minus f x)) := by
  change (plus f x, toConj (minus f x)) +
    ((negC f).prod (conjMap (posC f))) (0 : Conj U) = _
  rw [map_zero, add_zero]

theorem cpx_right (f : U →ₗ[ℝ] W) (x : U) :
    cpx f (0, toConj x) = (minus f x, toConj (plus f x)) := by
  change ((posC f).prod (negBar f)) (0 : U) +
    (minus f x, toConj (plus f x)) = _
  rw [map_zero, zero_add]

theorem cpx_real (f : U →ₗ[ℝ] W) (x : U) :
    cpx f (diagonal x) = diagonal (f x) := by
  apply Prod.ext
  · exact parts f x
  · change toConj (minus f x + plus f x) = toConj (f x)
    rw [add_comm, parts]

/-- The real diagonal spans the complexification over the complex numbers. -/
private theorem extReal {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {F G : SplitComplexification U →ₗ[ℂ] Z}
    (h : ∀ x, F (diagonal x) = G (diagonal x)) : F = G := by
  have left (x : U) : F (x, 0) = G (x, 0) := by
    have key : (2 : ℂ) • ((x, 0) : SplitComplexification U) =
        diagonal x - I • diagonal (I • x) := by
      apply Prod.ext
      · change (2 : ℂ) • x = x - I • I • x
        rw [two_smul ℂ, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
      · change (2 : ℂ) • (0 : Conj U) = toConj x - I • toConj (I • x)
        rw [toConj_smul, Complex.conj_I, smul_smul, mul_neg, Complex.I_mul_I,
          neg_neg, one_smul, sub_self, smul_zero]
    have e : (2 : ℂ) • F (x, 0) = (2 : ℂ) • G (x, 0) := by
      rw [← map_smul, ← map_smul, key]
      simp only [map_sub, map_smul, h]
    have e' := congrArg (fun a : Z => (2 : ℂ)⁻¹ • a) e
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
      one_smul] using e'
  apply LinearMap.ext
  rintro ⟨x, y⟩
  have dec : ((x, y) : SplitComplexification U) =
      (x, 0) + (diagonal (ofConj y) - (ofConj y, 0)) := by
    apply Prod.ext
    · change x = x + (ofConj y - ofConj y)
      rw [sub_self, add_zero]
    · change y = 0 + (y - 0)
      rw [sub_zero, zero_add]
  rw [dec]
  simp only [map_add, map_sub, h, left]

end Complexification

abbrev V (n : ℕ) := Fin n → ℂ
abbrev X (n m : ℕ) := V n × V m
abbrev Mat (m : ℕ) := V m →ₗ[ℂ] V m
abbrev Form (n m : ℕ) := V n →ₗ[ℝ] Mat m
abbrev CT (n m : ℕ) := SplitComplexification (X n m)
abbrev Q (n m : ℕ) := SplitComplexification (V n) × V m

variable {n m : ℕ}

def realMatrix (L : Mat m) : V m →L[ℝ] V m :=
  (L.restrictScalars ℝ).toContinuousLinearMap

def plug (L : Form n m) (z : V m) : V n →ₗ[ℝ] V m where
  toFun v := L v z
  map_add' a b := congrArg (fun T : Mat m => T z) (L.map_add a b)
  map_smul' c a := congrArg (fun T : Mat m => T z) (L.map_smul c a)

/-- The local covariant derivative of a section in the given smooth frame. -/
def cov (F : V n → Form n m) (q : V n → V m) (x : V n) : V n →ₗ[ℝ] V m :=
  (fderiv ℝ q x).toLinearMap + plug (F x) (q x)

theorem cov_constant (F : V n → Form n m) (x : V n) (z : V m) (v : V n) :
    cov F (fun _ => z) x v = F x v z := by
  change fderiv ℝ (fun _ : V n => z) x v + F x v z = F x v z
  simp

theorem cov_pos (F : V n → Form n m) (q : V n → V m) (x v : V n) :
    plus (cov F q x) v = plus (fderiv ℝ q x).toLinearMap v + plus (F x) v (q x) := by
  let d := fderiv ℝ q x
  let L := F x
  let z := q x
  change (1 / 2 : ℝ) • (d v + L v z - I • (d (I • v) + L (I • v) z)) =
    (1 / 2 : ℝ) • (d v - I • d (I • v)) +
    (1 / 2 : ℝ) • (L v z - I • L (I • v) z)
  simp only [smul_sub, smul_add]
  abel

theorem cov_neg (F : V n → Form n m) (q : V n → V m) (x v : V n) :
    minus (cov F q x) v = minus (fderiv ℝ q x).toLinearMap v + minus (F x) v (q x) := by
  let d := fderiv ℝ q x
  let L := F x
  let z := q x
  change (1 / 2 : ℝ) • (d v + L v z + I • (d (I • v) + L (I • v) z)) =
    (1 / 2 : ℝ) • (d v + I • d (I • v)) +
    (1 / 2 : ℝ) • (L v z + I • L (I • v) z)
  simp only [smul_add]
  abel

/-- Equality of the two covariant operators on germs of smooth sections. -/
def SameP (F G : V n → Form n m) (x : V n) : Prop :=
  ∀ q : V n → V m, ContDiffAt ℝ ∞ q x → ∀ v,
    plus (cov F q x) v = plus (cov G q x) v

def SameM (F G : V n → Form n m) (x : V n) : Prop :=
  ∀ q : V n → V m, ContDiffAt ℝ ∞ q x → ∀ v,
    minus (cov F q x) v = minus (cov G q x) v

theorem sameP_iff (F G : V n → Form n m) (x : V n) :
    SameP F G x ↔ ∀ v, plus (F x) v = plus (G x) v := by
  constructor
  · intro h v
    apply LinearMap.ext
    intro z
    have e := h (fun _ => z) contDiffAt_const v
    rw [cov_pos, cov_pos] at e
    exact add_left_cancel e
  · intro h q _ v
    rw [cov_pos, cov_pos, h]

theorem sameM_iff (F G : V n → Form n m) (x : V n) :
    SameM F G x ↔ ∀ v, minus (F x) v = minus (G x) v := by
  constructor
  · intro h v
    apply LinearMap.ext
    intro z
    have e := h (fun _ => z) contDiffAt_const v
    rw [cov_neg, cov_neg] at e
    exact add_left_cancel e
  · intro h q _ v
    rw [cov_neg, cov_neg, h]

/-- In a holomorphic frame the canonical Dolbeault operator differentiates
    the coefficient functions componentwise. This is the equality with D⁰¹. -/
def HolomorphicGauge (F : V n → Form n m) (x : V n) : Prop :=
  ∀ q : V n → V m, ContDiffAt ℝ ∞ q x → ∀ v,
    minus (cov F q x) v = minus (fderiv ℝ q x).toLinearMap v

theorem holomorphicGauge_iff (F : V n → Form n m) (x : V n) :
    HolomorphicGauge F x ↔ ∀ v, minus (F x) v = 0 := by
  constructor
  · intro h v
    apply LinearMap.ext
    intro z
    have e := h (fun _ => z) contDiffAt_const v
    rw [cov_neg] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  · intro h q _ v
    rw [cov_neg, h]
    simp

/-- The real horizontal lift is obtained by solving the parallel-transport
    equation for the velocity of the fiber coordinates. -/
def realH (L : Form n m) (z : V m) : V n →ₗ[ℝ] X n m :=
  (LinearMap.id : V n →ₗ[ℝ] V n).prod (-(plug L z))

theorem realH_val (L : Form n m) (z : V m) (v : V n) :
    realH L z v = (v, -(L v z)) := rfl

theorem realH_characterization (L : Form n m) (z : V m) (v : V n) (p : X n m) :
    p = realH L z v ↔ p.1 = v ∧ p.2 + L v z = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, neg_add_cancel _⟩
  · rintro ⟨h₁, h₂⟩
    have e := congrArg (fun y : V m => y - L v z) h₂
    simp only [add_sub_cancel_right, zero_sub] at e
    exact Prod.ext h₁ e

def df (n m : ℕ) : X n m →ₗ[ℂ] V n := LinearMap.fst ℂ (V n) (V m)

def full (L : Form n m) (z : V m) : SplitComplexification (V n) →ₗ[ℂ] CT n m :=
  cpx (realH L z)

def lift10 (L : Form n m) (z : V m) : V n →ₗ[ℂ] CT n m :=
  (full L z).comp (LinearMap.inl ℂ (V n) (Conj (V n)))

def lift01 (L : Form n m) (z : V m) : Conj (V n) →ₗ[ℂ] CT n m :=
  (full L z).comp (LinearMap.inr ℂ (V n) (Conj (V n)))

def barSwap (p : CT n m) : CT n m := (ofConj p.2, toConj p.1)

private theorem pos_realH (L : Form n m) (z : V m) (v : V n) :
    plus (realH L z) v = (v, -(plus L v z)) := by
  apply Prod.ext
  · change (1 / 2 : ℝ) • (v - I • I • v) = v
    rw [smul_smul I I, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, halfTwice]
  · change (1 / 2 : ℝ) • (-(L v z) - I • (-(L (I • v) z))) =
      -((1 / 2 : ℝ) • (L v z - I • L (I • v) z))
    simp only [smul_sub, smul_neg]
    abel

private theorem neg_realH (L : Form n m) (z : V m) (v : V n) :
    minus (realH L z) v = (0, -(minus L v z)) := by
  apply Prod.ext
  · change (1 / 2 : ℝ) • (v + I • I • v) = 0
    rw [smul_smul I I, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]
  · change (1 / 2 : ℝ) • (-(L v z) + I • (-(L (I • v) z))) =
      -((1 / 2 : ℝ) • (L v z + I • L (I • v) z))
    simp only [smul_add, smul_neg]
    abel

theorem lift10_val (L : Form n m) (z : V m) (v : V n) :
    lift10 L z v = ((v, -(plus L v z)), toConj ((0 : V n), -(minus L v z))) := by
  change cpx (realH L z) (v, 0) = _
  rw [cpx_left, pos_realH, neg_realH]

theorem lift01_val (L : Form n m) (z : V m) (v : V n) :
    lift01 L z (toConj v) =
      (((0 : V n), -(minus L v z)), toConj (v, -(plus L v z))) := by
  change cpx (realH L z) (0, toConj v) = _
  rw [cpx_right, pos_realH, neg_realH]

theorem full_projection (L : Form n m) (z : V m) (a : SplitComplexification (V n)) :
    projection (df n m) (full L z a) = a := by
  have e : (projection (df n m)).comp (full L z) = LinearMap.id := by
    apply extReal
    intro v
    change projection (df n m) (cpx (realH L z) (diagonal v)) = diagonal v
    rw [cpx_real] <;> rfl
  exact DFunLike.congr_fun e a

theorem full_decomposition (L : Form n m) (z : V m) (a : SplitComplexification (V n)) :
    full L z a = lift10 L z a.1 + lift01 L z a.2 := by
  have e : ((a.1, 0) : SplitComplexification (V n)) + (0, a.2) = a :=
    Prod.ext (add_zero _) (zero_add _)
  change full L z a = full L z (a.1, 0) + full L z (0, a.2)
  rw [← map_add, e]

theorem conjugate_lifts (L : Form n m) (z : V m) (v : V n) :
    lift01 L z (toConj v) = barSwap (lift10 L z v) := by
  rw [lift01_val, lift10_val] <;> rfl

/-- Coordinates in the quotient by the antiholomorphic vertical tangent. -/
def qmap (n m : ℕ) : CT n m →ₗ[ℂ] Q n m :=
  (projection (df n m)).prod
    ((LinearMap.snd ℂ (V n) (V m)).comp (LinearMap.fst ℂ (X n m) (Conj (X n m))))

def antiV (w : V m) : CT n m := (0, toConj ((0 : V n), w))

def rep (b : Q n m) (w : V m) : CT n m :=
  ((b.1.1, b.2), toConj (ofConj b.1.2, w))

theorem qmap_rep (b : Q n m) (w : V m) : qmap n m (rep b w) = b := rfl

theorem rep_qmap (p : CT n m) : rep (qmap n m p) (ofConj p.2).2 = p := rfl

theorem qmap_kernel (p : CT n m) :
    qmap n m p = 0 ↔ ∃ w : V m, p = antiV (n := n) w := by
  constructor
  · intro h
    refine ⟨(ofConj p.2).2, ?_⟩
    exact (rep_qmap p).symm.trans
      (congrArg (fun b : Q n m => rep b (ofConj p.2).2) h)
  · rintro ⟨w, rfl⟩
    rfl

def almost (L : Form n m) (z : V m) : V n →ₗ[ℂ] Q n m :=
  (qmap n m).comp (lift10 L z)

def dol (L : Form n m) (z : V m) : Conj (V n) →ₗ[ℂ] Q n m :=
  (qmap n m).comp (lift01 L z)

theorem almost_val (L : Form n m) (z : V m) (v : V n) :
    almost L z v = ((v, 0), -(plus L v z)) := by
  change qmap n m (lift10 L z v) = _
  rw [lift10_val] <;> rfl

theorem dol_val (L : Form n m) (z : V m) (v : V n) :
    dol L z (toConj v) = ((0, toConj v), -(minus L v z)) := by
  change qmap n m (lift01 L z (toConj v)) = _
  rw [lift01_val] <;> rfl

theorem dependencies (F G : V n → Form n m) (x : V n) :
    (SameP F G x → almost (F x) = almost (G x)) ∧
    (SameM F G x → dol (F x) = dol (G x)) := by
  constructor
  · intro h
    have e := (sameP_iff F G x).mp h
    funext z
    apply LinearMap.ext
    intro v
    rw [almost_val, almost_val, e]
  · intro h
    have e := (sameM_iff F G x).mp h
    funext z
    apply LinearMap.ext
    intro v
    change dol (F x) z (toConj (ofConj v)) = dol (G x) z (toConj (ofConj v))
    rw [dol_val, dol_val, e]

section Matrices

def axis (i : Fin n) : V n := fun j => if i = j then 1 else 0

private theorem axis_sum (v : V n) : (∑ i : Fin n, v i • axis i) = v := by
  funext j
  simp [Finset.sum_apply, axis, Pi.smul_apply, smul_eq_mul, mul_ite]

def Acoef (L : Form n m) (i : Fin n) (a b : Fin m) : ℂ :=
  plus L (axis i) (axis b) a

def Bcoef (L : Form n m) (i : Fin n) (a b : Fin m) : ℂ :=
  minus L (axis i) (axis b) a

private theorem matrix_action (T : Mat m) (z : V m) (a : Fin m) :
    T z a = ∑ b : Fin m, T (axis b) a * z b := by
  calc
    T z a = T (∑ b : Fin m, z b • axis b) a := by rw [axis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem typeP_matrix (L : Form n m) (v : V n) (a b : Fin m) :
    plus L v (axis b) a = ∑ i : Fin n, Acoef L i a b * v i := by
  calc
    _ = posC L (∑ i : Fin n, v i • axis i) (axis b) a := by rw [axis_sum] <;> rfl
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

private theorem typeM_matrix (L : Form n m) (v : V n) (a b : Fin m) :
    minus L v (axis b) a = ∑ i : Fin n, Bcoef L i a b * starRingEnd ℂ (v i) := by
  calc
    _ = negR L (∑ i : Fin n, v i • axis i) (axis b) a := by rw [axis_sum] <;> rfl
    _ = _ := by
      simp only [map_sum, negScalar, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

def barCoord (p : CT n m) (a : Fin m) : ℂ := starRingEnd ℂ ((ofConj p.2).2 a)

/-- The two one-form expansions, the projected base vectors, the two
    annihilating forms on Hᵢ, and all four signed vertical coefficients. -/
def Coordinates (L : Form n m) : Prop :=
  (∀ (v : V n) (a b : Fin m),
    plus L v (axis b) a = (∑ i : Fin n, Acoef L i a b * v i) ∧
    minus L v (axis b) a = (∑ i : Fin n, Bcoef L i a b * starRingEnd ℂ (v i))) ∧
  ∀ (z : V m) (i : Fin n),
    projection (df n m) (lift10 L z (axis i)) = (axis i, 0) ∧
    projection (df n m) (lift01 L z (toConj (axis i))) = (0, toConj (axis i)) ∧
    ∀ a : Fin m,
      let az := ∑ b : Fin m, Acoef L i a b * z b
      let bz := ∑ b : Fin m, Bcoef L i a b * z b
      let ca := ∑ b : Fin m, starRingEnd ℂ (Acoef L i a b) * starRingEnd ℂ (z b)
      let cb := ∑ b : Fin m, starRingEnd ℂ (Bcoef L i a b) * starRingEnd ℂ (z b)
      az + (lift10 L z (axis i)).1.2 a = 0 ∧
      cb + barCoord (lift10 L z (axis i)) a = 0 ∧
      (lift10 L z (axis i)).1.2 a = -az ∧
      barCoord (lift10 L z (axis i)) a = -cb ∧
      (lift01 L z (toConj (axis i))).1.2 a = -bz ∧
      barCoord (lift01 L z (toConj (axis i))) a = -ca

theorem coordinates (L : Form n m) : Coordinates L := by
  refine ⟨fun v a b => ⟨typeP_matrix L v a b, typeM_matrix L v a b⟩, ?_⟩
  intro z i
  refine ⟨full_projection L z (axis i, 0),
    full_projection L z (0, toConj (axis i)), ?_⟩
  intro a
  have ha : plus L (axis i) z a = ∑ b : Fin m, Acoef L i a b * z b :=
    matrix_action (plus L (axis i)) z a
  have hb : minus L (axis i) z a = ∑ b : Fin m, Bcoef L i a b * z b :=
    matrix_action (minus L (axis i)) z a
  simp only [lift10_val, lift01_val]
  simp only [barCoord, ofConj, toConj, Pi.neg_apply, ha, hb, map_neg,
    map_sum, map_mul, add_neg_cancel] <;> simp

end Matrices

/-- The unbarred vertical fields are holomorphic on each fiber. For the
    barred fields we test the underlying coordinates, which conjugates the
    numerical barred coefficients. This gives the relative and mixed
    relative holomorphicity assertions simultaneously. -/
def Relative (L : Form n m) : Prop :=
  ∀ v : V n,
    Differentiable ℂ (fun z => (lift10 L z v).1.2) ∧
    Differentiable ℂ (fun z => (ofConj (lift10 L z v).2).2) ∧
    Differentiable ℂ (fun z => (lift01 L z (toConj v)).1.2) ∧
    Differentiable ℂ (fun z => (ofConj (lift01 L z (toConj v)).2).2)

theorem relative (L : Form n m) : Relative L := by
  have h (T : Mat m) : Differentiable ℂ (fun z => -(T z)) :=
    T.toContinuousLinearMap.differentiable.neg
  intro v
  simp only [lift10_val, lift01_val]
  exact ⟨h (plus L v), h (minus L v), h (minus L v), h (plus L v)⟩

section VerticalBracket

private def continuousFamily (L : Form n m) : V n →L[ℝ] (V m →L[ℝ] V m) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v => realMatrix (L v)
       map_add' := by
         intro a b
         apply ContinuousLinearMap.ext
         intro z
         exact congrArg (fun T : Mat m => T z) (L.map_add a b)
       map_smul' := by
         intro c a
         apply ContinuousLinearMap.ext
         intro z
         exact congrArg (fun T : Mat m => T z) (L.map_smul c a) } :
      V n →ₗ[ℝ] (V m →L[ℝ] V m))

private theorem evalRule {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {M : P → V m →L[ℝ] V m} {M' : P →L[ℝ] (V m →L[ℝ] V m)}
    {f : P → V m} {f' : P →L[ℝ] V m} {p : P}
    (hM : HasFDerivAt M M' p) (hf : HasFDerivAt f f' p) :
    ∃ d : P →L[ℝ] V m, HasFDerivAt (fun y => M y (f y)) d p ∧
      ∀ v, d v = M' v (f p) + M p (f' v) := by
  refine ⟨_, hM.clm_apply hf, ?_⟩
  intro v
  first | rfl | exact add_comm _ _

private theorem derivative_negative_eval (L : Form n m) {b : V m → V n}
    {z : V m} (hb : DifferentiableAt ℝ b z) (w : V m) :
    fderiv ℝ (fun y => -(L (b y) y)) z w =
      -(L (fderiv ℝ b z w) z + L (b z) w) := by
  obtain ⟨d, hd, he⟩ := evalRule
    ((continuousFamily L).hasFDerivAt.comp z hb.hasFDerivAt)
    (ContinuousLinearMap.id ℝ (V m)).hasFDerivAt
  have e : fderiv ℝ (fun y => -(L (b y) y)) z = -d := hd.neg.fderiv
  rw [e]
  change -(d w) = _
  exact congrArg (fun a : V m => -a) (he w)

/-- The two Wirtinger derivatives on a fiber, evaluated on a direction and
    its conjugate, respectively. -/
def dz (f : V m → V n) (z w : V m) : V n :=
  plus (fderiv ℝ f z).toLinearMap w

def dzbar (f : V m → V n) (z w : V m) : V n :=
  minus (fderiv ℝ f z).toLinearMap w

private theorem dz_zero (z w : V m) : dz (fun _ : V m => (0 : V n)) z w = 0 := by
  simp [dz, plus]

private theorem dzbar_zero (z w : V m) :
    dzbar (fun _ : V m => (0 : V n)) z w = 0 := by
  simp [dzbar, minus]

/-- The product rule cancels the derivative of the complex-linear fiber
    factor in the antiholomorphic direction. -/
private theorem dzbar_eval (L : Form n m) {b : V m → V n} {z : V m}
    (hb : DifferentiableAt ℝ b z) (w : V m) :
    dzbar (fun y => -(L (b y) y)) z w =
      -((minus (L.comp (fderiv ℝ b z).toLinearMap) w) z) := by
  change (1 / 2 : ℝ) • (fderiv ℝ (fun y => -(L (b y) y)) z w +
      I • fderiv ℝ (fun y => -(L (b y) y)) z (I • w)) =
    -((1 / 2 : ℝ) • (L (fderiv ℝ b z w) z + I • L (fderiv ℝ b z (I • w)) z))
  rw [derivative_negative_eval L hb w, derivative_negative_eval L hb (I • w),
    map_smul (L (b z)), ← smul_neg (1 / 2 : ℝ)]
  apply congrArg (fun a : V m => (1 / 2 : ℝ) • a)
  simp only [smul_neg, smul_add, smul_smul I I, Complex.I_mul_I, neg_one_smul]
  abel

private theorem chainP (L : Form n m) (d : V m →ₗ[ℝ] V n) (w : V m) :
    minus ((posR L).comp d) w = plus L (minus d w) := by
  change (1 / 2 : ℝ) • (posR L (d w) + I • posR L (d (I • w))) =
    posR L ((1 / 2 : ℝ) • (d w + I • d (I • w)))
  rw [map_smul (posR L), map_add (posR L), posI]

private theorem chainM (L : Form n m) (d : V m →ₗ[ℝ] V n) (w : V m) :
    minus ((negR L).comp d) w = minus L (plus d w) := by
  change (1 / 2 : ℝ) • (negR L (d w) + I • negR L (d (I • w))) =
    negR L ((1 / 2 : ℝ) • (d w - I • d (I • w)))
  rw [map_smul (negR L), map_sub (negR L), negI, sub_neg_eq_add]

/-- Coordinate Lie bracket [A,Y] at (x,z), where A is an arbitrary barred
    vertical vector field with underlying coefficient a. Only the restriction
    of Y to the fiber is needed in dY(A). The term dA(Y) uses the full real
    differential of a, complexified, in its conjugate slot. -/
def bracketBar (x : V n) (a : X n m → V m) (Y : V m → CT n m) (z : V m) : CT n m :=
  let w := a (x, z)
  ((dzbar (fun y => (Y y).1.1) z w, dzbar (fun y => (Y y).1.2) z w),
    toConj (dz (fun y => (ofConj (Y y).2).1) z w,
      dz (fun y => (ofConj (Y y).2).2) z w -
        ofConj ((cpx (fderiv ℝ a (x, z)).toLinearMap (Y z)).2)))

/-- The lifting condition in the quotient coordinates. The arbitrary base
    coefficient b allows variable sections of the image. The arbitrary
    coefficient r allows every representative modulo the barred vertical
    tangent, by rep_qmap. Membership of the bracket in the sum of the two
    distributions is exactly membership of its quotient in the image. -/
def Lifting {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (x : V n) (P : V m → Y →ₗ[ℂ] Q n m) (inc : V n → Y) : Prop :=
  ∀ (z : V m) (a : X n m → V m) (b : V m → V n) (r : V m → V m),
    DifferentiableAt ℝ a (x, z) → DifferentiableAt ℝ b z → DifferentiableAt ℝ r z →
    ∃ v : Y, qmap n m (bracketBar x a (fun y => rep (P y (inc (b y))) (r y)) z) = P z v

theorem lifting10 (x : V n) (L : Form n m) : Lifting x (almost L) id := by
  intro z a b r _ hb _
  refine ⟨dzbar b z (a (x, z)), ?_⟩
  have hy : (fun y : V m => rep (almost L y (id (b y))) (r y)) =
      (fun y : V m => ((b y, -(posR L (b y) y)), toConj ((0 : V n), r y))) := by
    funext y
    rw [almost_val] <;> rfl
  rw [hy, almost_val]
  change ((dzbar b z (a (x, z)),
      toConj (dz (fun _ : V m => (0 : V n)) z (a (x, z)))),
      dzbar (fun y => -(posR L (b y) y)) z (a (x, z))) = _
  rw [dz_zero, dzbar_eval (posR L) hb, chainP] <;> rfl

theorem lifting01 (x : V n) (L : Form n m) :
    Lifting x (dol L) (toConj (F := V n)) := by
  intro z a b r _ hb _
  refine ⟨toConj (dz b z (a (x, z))), ?_⟩
  have hy : (fun y : V m => rep (dol L y (toConj (b y))) (r y)) =
      (fun y : V m => (((0 : V n), -(negR L (b y) y)), toConj (b y, r y))) := by
    funext y
    rw [dol_val] <;> rfl
  rw [hy, dol_val]
  change ((dzbar (fun _ : V m => (0 : V n)) z (a (x, z)),
      toConj (dz b z (a (x, z)))),
      dzbar (fun y => -(negR L (b y) y)) z (a (x, z))) = _
  rw [dzbar_zero, dzbar_eval (negR L) hb, chainM] <;> rfl

end VerticalBracket

section Atlas

/-- The transition from the coordinates of frame i to those of frame j.
    Extension by zero outside the open overlap is immaterial to derivatives
    at points of the overlap. -/
def overlapMatrix {S : Type u} [TopologicalSpace S] {E : S → Type v}
    [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)] {ι : Type w}
    (c : ι → OpenPartialHomeomorph S (V n))
    (b : ∀ i s, s ∈ (c i).source → E s ≃ₗ[ℂ] V m)
    (i j : ι) (s : S) : Mat m := by
  classical
  exact if h : s ∈ (c i).source ∧ s ∈ (c j).source then
    ((b i s h.1).symm.trans (b j s h.2)).toLinearMap else 0

/-- A complex-manifold atlas together with local complex-linear frame
    coordinates on the actual fibers E s. Smoothness of a vector-bundle
    atlas is smoothness of the transition matrices in the base charts.
    The frame equivalence gives rank m. The chart model gives dimension n. -/
structure Atlas (n m : ℕ) (S : Type u) [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] (E : S → Type v)
    [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)] (ι : Type w) where
  chart : ι → OpenPartialHomeomorph S (V n)
  cover : ∀ s, ∃ i, s ∈ (chart i).source
  hol : ∀ i j s, s ∈ (chart i).source → s ∈ (chart j).source →
    DifferentiableAt ℂ (fun t => chart j ((chart i).symm t)) (chart i s)
  frame : ∀ i s, s ∈ (chart i).source → E s ≃ₗ[ℂ] V m
  smooth : ∀ i j s, s ∈ (chart i).source → s ∈ (chart j).source →
    ContDiffAt ℝ ∞ (fun t => realMatrix
      (overlapMatrix (E := E) chart frame i j ((chart i).symm t))) (chart i s)

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  {E : S → Type v} [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)] {ι : Type w}

def gauge (A : Atlas n m S E ι) (i j : ι) (s : S) : Mat m :=
  overlapMatrix (E := E) A.chart A.frame i j s

def gaugeCurve (A : Atlas n m S E ι) (i j : ι) (x : V n) : V m →L[ℝ] V m :=
  realMatrix (gauge A i j ((A.chart i).symm x))

def jac (A : Atlas n m S E ι) (i j : ι) (s : S) : V n →ₗ[ℂ] V n :=
  (fderiv ℂ (fun t => A.chart j ((A.chart i).symm t)) (A.chart i s)).toLinearMap

def dGauge (A : Atlas n m S E ι) (i j : ι) (s : S) (v : V n) (z : V m) : V m :=
  fderiv ℝ (gaugeCurve A i j) (A.chart i s) v z

/-- The usual connection one-form definition in a smooth bundle atlas.
    The overlap law is dG + ωⱼ G = G ωᵢ, with the base differential
    inserted in ωⱼ. Smoothness is tested on coefficients of the one-form. -/
structure Connection (A : Atlas n m S E ι) where
  form : ι → V n → Form n m
  smooth : ∀ i s, s ∈ (A.chart i).source → ∀ v : V n,
    ContDiffAt ℝ ∞ (fun x => realMatrix (form i x v)) (A.chart i s)
  law : ∀ i j s, s ∈ (A.chart i).source → s ∈ (A.chart j).source →
    ∀ (z : V m) (v : V n),
    dGauge A i j s v z + form j (A.chart j s) (jac A i j s v) (gauge A i j s z) =
      gauge A i j s (form i (A.chart i s) v z)

/-- Tangent transition in adapted coordinates. The base component is the
    underlying real map of the holomorphic chart differential. The second
    component differentiates the actual fiber-coordinate change G(x)z. -/
def step (A : Atlas n m S E ι) (i j : ι) (s : S) (z : V m) : X n m →ₗ[ℝ] X n m :=
  (((jac A i j s).restrictScalars ℝ).comp (LinearMap.fst ℝ (V n) (V m))).prod
    (fderiv ℝ (fun p : X n m => gaugeCurve A i j p.1 p.2) (A.chart i s, z)).toLinearMap

theorem step_val (A : Atlas n m S E ι) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z : V m) (v : V n) (w : V m) :
    step A i j s z (v, w) =
      (jac A i j s v, dGauge A i j s v z + gauge A i j s w) := by
  have hg : DifferentiableAt ℝ (gaugeCurve A i j) (A.chart i s) :=
    (A.smooth i j s hi hj).differentiableAt (by simp)
  obtain ⟨d, hd, he⟩ := evalRule
    (hg.hasFDerivAt.comp (A.chart i s, z)
      (ContinuousLinearMap.fst ℝ (V n) (V m)).hasFDerivAt)
    (ContinuousLinearMap.snd ℝ (V n) (V m)).hasFDerivAt
  have e : fderiv ℝ (fun p : X n m => gaugeCurve A i j p.1 p.2)
      (A.chart i s, z) = d := hd.fderiv
  apply Prod.ext
  · rfl
  · change fderiv ℝ (fun p : X n m => gaugeCurve A i j p.1 p.2)
      (A.chart i s, z) (v, w) = dGauge A i j s v z + gauge A i j s w
    rw [e, he]
    change dGauge A i j s v z + gaugeCurve A i j (A.chart i s) w = _
    have h : gaugeCurve A i j (A.chart i s) w = gauge A i j s w := by
      change gauge A i j ((A.chart i).symm (A.chart i s)) w = _
      rw [(A.chart i).left_inv hi]
    rw [h]

variable {A : Atlas n m S E ι}

theorem real_overlap (D : Connection A) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z : V m) (v : V n) :
    step A i j s z (realH (D.form i (A.chart i s)) z v) =
      realH (D.form j (A.chart j s)) (gauge A i j s z) (jac A i j s v) := by
  have algebra (a b c : V m) (h : a + b = c) : a + -c = -b := by
    rw [← h]
    abel
  rw [realH_val, realH_val, step_val A i j s hi hj, map_neg]
  exact Prod.ext rfl (algebra _ _ _ (D.law i j s hi hj z v))

theorem complex_overlap (D : Connection A) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z : V m) (a : SplitComplexification (V n)) :
    cpx (step A i j s z) (full (D.form i (A.chart i s)) z a) =
      full (D.form j (A.chart j s)) (gauge A i j s z) (projection (jac A i j s) a) := by
  have e : (cpx (step A i j s z)).comp (full (D.form i (A.chart i s)) z) =
      (full (D.form j (A.chart j s)) (gauge A i j s z)).comp (projection (jac A i j s)) := by
    apply extReal
    intro v
    change cpx (step A i j s z) (cpx (realH (D.form i (A.chart i s)) z) (diagonal v)) =
      cpx (realH (D.form j (A.chart j s)) (gauge A i j s z)) (diagonal (jac A i j s v))
    simp only [cpx_real, real_overlap D i j s hi hj]
  exact DFunLike.congr_fun e a

private theorem step_projection (A : Atlas n m S E ι) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z : V m) (a : CT n m) :
    projection (jac A i j s) (projection (df n m) a) =
      projection (df n m) (cpx (step A i j s z) a) := by
  have e : (projection (jac A i j s)).comp (projection (df n m)) =
      (projection (df n m)).comp (cpx (step A i j s z)) := by
    apply extReal
    rintro ⟨v, w⟩
    change diagonal (jac A i j s v) =
      projection (df n m) (cpx (step A i j s z) (diagonal (v, w)))
    rw [cpx_real, step_val A i j s hi hj] <;> rfl
  exact DFunLike.congr_fun e a

private theorem step_anti (A : Atlas n m S E ι) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z w : V m) :
    cpx (step A i j s z) (antiV (n := n) w) = antiV (n := n) (gauge A i j s w) := by
  let k := LinearMap.inr ℂ (V n) (V m)
  have e : (cpx (step A i j s z)).comp (projection k) =
      (projection k).comp (projection (gauge A i j s)) := by
    apply extReal
    intro y
    change cpx (step A i j s z) (diagonal ((0 : V n), y)) =
      diagonal ((0 : V n), gauge A i j s y)
    rw [cpx_real, step_val A i j s hi hj]
    simp [dGauge]
  have h := DFunLike.congr_fun e ((0, toConj w) : SplitComplexification (V m))
  change cpx (step A i j s z) (antiV (n := n) w) =
    (((0 : V n), gauge A i j s 0), toConj ((0 : V n), gauge A i j s w)) at h
  rw [map_zero] at h
  exact h

/-- The complex lift and both of its quotient operators agree on overlaps.
    The second assertion makes the induced transition on quotient classes
    independent of their representatives. -/
def QuotientGluing (D : Connection A) : Prop :=
  ∀ i j s, s ∈ (A.chart i).source → s ∈ (A.chart j).source → ∀ z : V m,
    let U := D.form i (A.chart i s)
    let W := D.form j (A.chart j s)
    let R := cpx (step A i j s z)
    let g := gauge A i j s z
    (∀ a, R (full U z a) = full W g (projection (jac A i j s) a)) ∧
    (∀ a b, qmap n m a = qmap n m b → qmap n m (R a) = qmap n m (R b)) ∧
    (∀ v, qmap n m (R (lift10 U z v)) = almost W g (jac A i j s v)) ∧
    (∀ v, qmap n m (R (lift01 U z (toConj v))) = dol W g (toConj (jac A i j s v)))

theorem quotient_gluing (D : Connection A) : QuotientGluing D := by
  intro i j s hi hj z
  refine ⟨complex_overlap D i j s hi hj z, ?_, ?_, ?_⟩
  · intro a b h
    obtain ⟨w, hw⟩ := (qmap_kernel (a - b)).mp (by rw [map_sub, h, sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, hw, step_anti A i j s hi hj] <;> rfl
  · intro v
    have h := complex_overlap D i j s hi hj z (v, 0)
    have hz : projection (jac A i j s) (v, 0) = (jac A i j s v, 0) :=
      Prod.ext rfl (map_zero (conjMap (jac A i j s)))
    rw [hz] at h
    exact congrArg (qmap n m) h
  · intro v
    have h := complex_overlap D i j s hi hj z (0, toConj v)
    have hz : projection (jac A i j s) (0, toConj v) = (0, toConj (jac A i j s v)) :=
      Prod.ext (map_zero (jac A i j s)) rfl
    rw [hz] at h
    exact congrArg (qmap n m) h

/-- Smoothness of the vertical coefficients of the real and complex lifts.
    Their base components are constant in adapted coordinates. -/
def SmoothCoefficients (F : V n → Form n m) (x : V n) : Prop :=
  ∀ (z : V m) (v : V n),
    ContDiffAt ℝ ∞ (fun p : X n m => (realH (F p.1) p.2 v).2) (x, z) ∧
    ContDiffAt ℝ ∞ (fun p : X n m => (lift10 (F p.1) p.2 v).1.2) (x, z) ∧
    ContDiffAt ℝ ∞ (fun p : X n m => (ofConj (lift10 (F p.1) p.2 v).2).2) (x, z) ∧
    ContDiffAt ℝ ∞ (fun p : X n m => (lift01 (F p.1) p.2 (toConj v)).1.2) (x, z) ∧
    ContDiffAt ℝ ∞ (fun p : X n m => (ofConj (lift01 (F p.1) p.2 (toConj v)).2).2) (x, z)

theorem smooth_coefficients (D : Connection A) (i : ι) (s : S)
    (hi : s ∈ (A.chart i).source) : SmoothCoefficients (D.form i) (A.chart i s) := by
  intro z v
  let x := A.chart i s
  let F := D.form i
  have hf : ContDiffAt ℝ ∞ (fun p : X n m => p.1) (x, z) := contDiff_fst.contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun p : X n m => p.2) (x, z) := contDiff_snd.contDiffAt
  have h (a : V n) : ContDiffAt ℝ ∞ (fun p : X n m => F p.1 a p.2) (x, z) := by
    exact ((D.smooth i s hi a).comp (x, z) hf).clm_apply hs
  have hc : ContDiffAt ℝ ∞ (fun _ : X n m => (1 / 2 : ℝ)) (x, z) := contDiffAt_const
  have hI : ContDiffAt ℝ ∞ (fun _ : X n m => I) (x, z) := contDiffAt_const
  have hp : ContDiffAt ℝ ∞ (fun p : X n m => plus (F p.1) v p.2) (x, z) := by
    change ContDiffAt ℝ ∞ (fun p : X n m =>
      (1 / 2 : ℝ) • (F p.1 v p.2 - I • F p.1 (I • v) p.2)) (x, z)
    exact hc.smul ((h v).sub (hI.smul (h (I • v))))
  have hm : ContDiffAt ℝ ∞ (fun p : X n m => minus (F p.1) v p.2) (x, z) := by
    change ContDiffAt ℝ ∞ (fun p : X n m =>
      (1 / 2 : ℝ) • (F p.1 v p.2 + I • F p.1 (I • v) p.2)) (x, z)
    exact hc.smul ((h v).add (hI.smul (h (I • v))))
  simp only [lift10_val, lift01_val]
  exact ⟨(h v).neg, hp.neg, hm.neg, hm.neg, hp.neg⟩

end Atlas

section CompatibleCoordinates

variable {K : Type*} [Field K] {κ : Type*} {U W : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- The tangent-vector space in the compatible-coordinate presentation. -/
def compatible (t : κ → κ → U →ₗ[K] U) : Submodule K (κ → U) where
  carrier := {a | ∀ i j, t i j (a i) = a j}
  zero_mem' := fun i j => map_zero (t i j)
  add_mem' := by
    intro a b ha hb i j
    change t i j (a i + b i) = a j + b j
    rw [map_add, ha i j, hb i j]
  smul_mem' := by
    intro c a ha i j
    change t i j (c • a i) = c • a j
    rw [map_smul, ha i j]

private def assemble (t : κ → κ → U →ₗ[K] U) (r : κ → κ → W →ₗ[K] W)
    (f : κ → U →ₗ[K] W) (h : ∀ i j a, r i j (f i a) = f j (t i j a)) :
    compatible t →ₗ[K] compatible r where
  toFun a := ⟨fun i => f i (a.val i), by
    intro i j
    change r i j (f i (a.val i)) = f j (a.val j)
    rw [h, a.property i j]⟩
  map_add' a b := by
    apply Subtype.ext
    funext i
    exact map_add (f i) (a.val i) (b.val i)
  map_smul' c a := by
    apply Subtype.ext
    funext i
    exact map_smul (f i) c (a.val i)

def SplitInFrames (t : κ → κ → U →ₗ[K] U) (r : κ → κ → W →ₗ[K] W)
    (pr : W →ₗ[K] U) (f : κ → U →ₗ[K] W) : Prop :=
  ∃ (p : compatible r →ₗ[K] compatible t) (l : compatible t →ₗ[K] compatible r),
    (∀ a i, (p a).val i = pr (a.val i)) ∧
    (∀ a i, (l a).val i = f i (a.val i)) ∧ p.comp l = LinearMap.id

private theorem makeSplitting (t : κ → κ → U →ₗ[K] U) (r : κ → κ → W →ₗ[K] W)
    (pr : W →ₗ[K] U) (f : κ → U →ₗ[K] W)
    (hp : ∀ i j a, t i j (pr a) = pr (r i j a))
    (hf : ∀ i j a, r i j (f i a) = f j (t i j a))
    (hs : ∀ i a, pr (f i a) = a) : SplitInFrames t r pr f := by
  refine ⟨assemble r t (fun _ => pr) hp, assemble t r f hf,
    fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext i
  exact hs i (a.val i)

end CompatibleCoordinates

section GlobalSplittings

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  {E : S → Type v} [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)] {ι : Type w}
  {A : Atlas n m S E ι}

abbrev IndexAt (A : Atlas n m S E ι) (s : S) := {i : ι // s ∈ (A.chart i).source}

def fiberCoord (A : Atlas n m S E ι) (s : S) (e : E s) (i : IndexAt A s) : V m :=
  A.frame i.val s i.property e

private theorem gauge_fiberCoord (A : Atlas n m S E ι) (s : S) (e : E s)
    (i j : IndexAt A s) :
    gauge A i.val j.val s (fiberCoord A s e i) = fiberCoord A s e j := by
  unfold gauge overlapMatrix
  rw [dif_pos (And.intro i.property j.property)]
  change A.frame j.val s j.property
    ((A.frame i.val s i.property).symm (A.frame i.val s i.property e)) =
    A.frame j.val s j.property e
  rw [LinearEquiv.symm_apply_apply]

/-- Actual right inverses on the spaces of compatible real and complex
    tangent vectors over the point e of the total space. -/
def GlobalAt (D : Connection A) (s : S) (e : E s) : Prop :=
  SplitInFrames
    (fun i j : IndexAt A s => (jac A i.val j.val s).restrictScalars ℝ)
    (fun i j : IndexAt A s => step A i.val j.val s (fiberCoord A s e i))
    ((df n m).restrictScalars ℝ)
    (fun i : IndexAt A s => realH (D.form i.val (A.chart i.val s)) (fiberCoord A s e i)) ∧
  SplitInFrames
    (fun i j : IndexAt A s => projection (jac A i.val j.val s))
    (fun i j : IndexAt A s => cpx (step A i.val j.val s (fiberCoord A s e i)))
    (projection (df n m))
    (fun i : IndexAt A s => full (D.form i.val (A.chart i.val s)) (fiberCoord A s e i))

theorem global_at (D : Connection A) (s : S) (e : E s) : GlobalAt D s e := by
  constructor
  · apply makeSplitting
    · rintro i j ⟨v, w⟩
      change jac A i.val j.val s v = (step A i.val j.val s (fiberCoord A s e i) (v, w)).1
      rw [step_val A i.val j.val s i.property j.property] <;> rfl
    · intro i j v
      have h := real_overlap D i.val j.val s i.property j.property (fiberCoord A s e i) v
      rw [gauge_fiberCoord A s e i j] at h
      exact h
    · intro i v
      rfl
  · apply makeSplitting
    · intro i j a
      exact step_projection A i.val j.val s i.property j.property (fiberCoord A s e i) a
    · intro i j a
      have h := complex_overlap D i.val j.val s i.property j.property (fiberCoord A s e i) a
      rw [gauge_fiberCoord A s e i j] at h
      exact h
    · intro i a
      exact full_projection _ _ a

end GlobalSplittings

section NonDetermination

/- The non-determination assertions require actual differing connections.
   We take the trivial holomorphic line over the complex line, and perturb
   the flat connection separately by the two types of a real one-form. -/

def lineChart (_ : Unit) := OpenPartialHomeomorph.refl (V 1)

def lineFrame (i : Unit) (s : V 1) (_ : s ∈ (lineChart i).source) :
    V 1 ≃ₗ[ℂ] V 1 := LinearEquiv.refl ℂ (V 1)

private theorem line_matrix (i j : Unit) (s : V 1) :
    overlapMatrix (E := fun _ : V 1 => V 1) lineChart lineFrame i j s =
      (LinearMap.id : Mat 1) := by
  have h : s ∈ (lineChart i).source ∧ s ∈ (lineChart j).source :=
    ⟨Set.mem_univ _, Set.mem_univ _⟩
  unfold overlapMatrix
  rw [dif_pos h] <;> rfl

def lineAtlas : Atlas 1 1 (V 1) (fun _ => V 1) Unit where
  chart := lineChart
  cover s := ⟨(), Set.mem_univ s⟩
  hol := by
    intro i j s _ _
    change DifferentiableAt ℂ (fun t : V 1 => t) s
    exact differentiableAt_id
  frame := lineFrame
  smooth := by
    intro i j s _ _
    change ContDiffAt ℝ ∞ (fun t : V 1 => realMatrix
      (overlapMatrix (E := fun _ : V 1 => V 1) lineChart lineFrame i j t)) s
    simp only [line_matrix] <;> exact contDiffAt_const

def lineConnection (L : Form 1 1) : Connection lineAtlas where
  form _ _ := L
  smooth := by
    intro i s _ v
    exact contDiffAt_const
  law := by
    intro i j s _ _ z v
    have hj : jac lineAtlas i j s v = v := by
      change fderiv ℂ (fun t : V 1 => t) s v = v
      have h : fderiv ℂ (fun t : V 1 => t) s = ContinuousLinearMap.id ℂ (V 1) :=
        (ContinuousLinearMap.id ℂ (V 1)).hasFDerivAt.fderiv
      rw [h] <;> rfl
    have hg (w : V 1) : gauge lineAtlas i j s w = w :=
      congrArg (fun T : Mat 1 => T w) (line_matrix i j s)
    have hc : gaugeCurve lineAtlas i j = fun _ => realMatrix (LinearMap.id : Mat 1) := by
      funext t
      exact congrArg (fun T : Mat 1 => realMatrix T) (line_matrix i j t)
    have hd : dGauge lineAtlas i j s v z = 0 := by
      unfold dGauge
      rw [hc]
      simp
    simp only [hd, hg, hj, zero_add]

def probe : Form 1 1 :=
  (Complex.reCLM.toLinearMap.comp
    (LinearMap.proj (0 : Fin 1) : V 1 →ₗ[ℝ] ℂ)).smulRight (LinearMap.id : Mat 1)

def ones : V 1 := fun _ => 1

private theorem probe_nonzero :
    plus probe ones ones ≠ 0 ∧ minus probe ones ones ≠ 0 := by
  have h₁ : probe ones = (LinearMap.id : Mat 1) := by
    change (1 : ℂ).re • (LinearMap.id : Mat 1) = _
    rw [Complex.one_re, one_smul]
  have hI : probe (I • ones) = 0 := by
    change (I * (1 : ℂ)).re • (LinearMap.id : Mat 1) = _
    rw [mul_one, Complex.I_re, zero_smul]
  have hu : ones ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h (0 : Fin 1))
  have hn : (1 / 2 : ℝ) • ones ≠ 0 :=
    smul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0) hu
  unfold plus minus
  rw [h₁, hI, smul_zero, sub_zero, add_zero]
  exact ⟨hn, hn⟩

private theorem pure_projections (L : Form n m) :
    (∀ v, minus (posR L) v = 0) ∧ (∀ v, plus (negR L) v = 0) := by
  constructor
  · intro v
    unfold minus
    rw [posI, smul_smul I I, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]
  · intro v
    unfold plus
    rw [negI, smul_neg I, smul_smul I I, Complex.I_mul_I, neg_one_smul,
      neg_neg, sub_self, smul_zero]

/-- The flat connection and its pure perturbations give counterexamples
    even in a global frame. In the first pair the common D⁰¹ is exactly the
    canonical Dolbeault operator of the trivial holomorphic line. -/
def NonDetermination : Prop :=
  ∃ D P M : Connection lineAtlas, ∀ x : V 1,
    HolomorphicGauge (D.form ()) x ∧ HolomorphicGauge (P.form ()) x ∧
    SameM (D.form ()) (P.form ()) x ∧ SameP (D.form ()) (M.form ()) x ∧
    dol (D.form () x) = dol (P.form () x) ∧
    almost (D.form () x) = almost (M.form () x) ∧
    lift01 (D.form () x) ones (toConj ones) ≠ lift01 (P.form () x) ones (toConj ones) ∧
    lift10 (D.form () x) ones ones ≠ lift10 (M.form () x) ones ones

theorem non_determination : NonDetermination := by
  refine ⟨lineConnection 0, lineConnection (posR probe), lineConnection (negR probe), ?_⟩
  intro x
  let O : V 1 → Form 1 1 := fun _ => 0
  let P : V 1 → Form 1 1 := fun _ => posR probe
  let M : V 1 → Form 1 1 := fun _ => negR probe
  have p₀ (v : V 1) : plus (0 : Form 1 1) v = 0 := by simp [plus]
  have m₀ (v : V 1) : minus (0 : Form 1 1) v = 0 := by simp [minus]
  obtain ⟨mp, pm⟩ := pure_projections probe
  have hp : SameM O P x := (sameM_iff O P x).mpr
    (fun v => (m₀ v).trans (mp v).symm)
  have hm : SameP O M x := (sameP_iff O M x).mpr
    (fun v => (p₀ v).trans (pm v).symm)
  have pp : plus (posR probe) ones = plus probe ones := by
    have h := parts (posR probe) ones
    rw [mp, add_zero] at h
    exact h
  have mm : minus (negR probe) ones = minus probe ones := by
    have h := parts (negR probe) ones
    rw [pm, zero_add] at h
    exact h
  refine ⟨(holomorphicGauge_iff O x).mpr m₀, (holomorphicGauge_iff P x).mpr mp,
    hp, hm, (dependencies O P x).2 hp, (dependencies O M x).1 hm, ?_, ?_⟩
  · intro h
    change lift01 (0 : Form 1 1) ones (toConj ones) =
      lift01 (posR probe) ones (toConj ones) at h
    rw [lift01_val, lift01_val] at h
    have k := congrArg (fun t : CT 1 1 => (ofConj t.2).2) h
    change -(plus (0 : Form 1 1) ones ones) = -(plus (posR probe) ones ones) at k
    rw [p₀, pp] at k
    exact probe_nonzero.1 (neg_inj.mp k).symm
  · intro h
    change lift10 (0 : Form 1 1) ones ones = lift10 (negR probe) ones ones at h
    rw [lift10_val, lift10_val] at h
    have k := congrArg (fun t : CT 1 1 => (ofConj t.2).2) h
    change -(minus (0 : Form 1 1) ones ones) = -(minus (negR probe) ones ones) at k
    rw [m₀, mm] at k
    exact probe_nonzero.2 (neg_inj.mp k).symm

end NonDetermination

/-- The assertions of Example 2.17 in one arbitrary adapted frame at x.
    The two formulas with arbitrary base directions imply the displayed
    coordinate lifts. Coordinates also records their finite matrix sums. -/
def LocalResult (F : V n → Form n m) (x : V n) : Prop :=
  (∀ z v, cov F (fun _ => z) x v = F x v z) ∧
  (∀ q v, plus (cov F q x) v + minus (cov F q x) v = cov F q x v) ∧
  (∀ v, plus (F x) v + minus (F x) v = F x v) ∧
  (∀ z v (p : X n m), p = realH (F x) z v ↔ p.1 = v ∧ p.2 + F x v z = 0) ∧
  (∀ z v, full (F x) z (diagonal v) = diagonal (realH (F x) z v)) ∧
  (∀ z a, projection (df n m) (full (F x) z a) = a ∧
    full (F x) z a = lift10 (F x) z a.1 + lift01 (F x) z a.2) ∧
  (∀ z v, lift01 (F x) z (toConj v) = barSwap (lift10 (F x) z v)) ∧
  (∀ z v, lift10 (F x) z v =
    ((v, -(plus (F x) v z)), toConj ((0 : V n), -(minus (F x) v z)))) ∧
  (∀ z v, lift01 (F x) z (toConj v) =
    (((0 : V n), -(minus (F x) v z)), toConj (v, -(plus (F x) v z)))) ∧
  Coordinates (F x) ∧ SmoothCoefficients F x ∧ Relative (F x) ∧
  Lifting x (almost (F x)) id ∧ Lifting x (dol (F x)) (toConj (F := V n)) ∧
  (∀ z v, almost (F x) z v = ((v, 0), -(plus (F x) v z)) ∧
    dol (F x) z (toConj v) = ((0, toConj v), -(minus (F x) v z))) ∧
  (∀ G : V n → Form n m, (SameP F G x → almost (F x) = almost (G x)) ∧
    (SameM F G x → dol (F x) = dol (G x))) ∧
  (HolomorphicGauge F x ↔ ∀ v, minus (F x) v = 0)

/-- Li–Sheng, Example 2.17. The real and complex splittings are defined
    on every fiber of the tangent sequence. Their quotient operators glue.
    The local formulas include smoothness, both lifting conditions, the
    holomorphic-frame specialization, and the separate dependencies of the
    two quotient operators. The final conjunct witnesses failure of the
    corresponding dependencies for the full lifts. -/
theorem example217 {S : Type u} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] {E : S → Type v}
    [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)] {ι : Type w}
    {A : Atlas n m S E ι} (D : Connection A) :
    (∀ s (e : E s), GlobalAt D s e) ∧ QuotientGluing D ∧
    Function.Surjective (qmap n m) ∧
    (∀ p : CT n m, qmap n m p = 0 ↔ ∃ w : V m, p = antiV (n := n) w) ∧
    (∀ i s, s ∈ (A.chart i).source → LocalResult (D.form i) (A.chart i s)) ∧
    NonDetermination := by
  refine ⟨global_at D, quotient_gluing D, fun b => ⟨rep b 0, qmap_rep b 0⟩,
    qmap_kernel, ?_, non_determination⟩
  intro i s hi
  let F := D.form i
  let x := A.chart i s
  refine ⟨cov_constant F x, fun q v => parts (cov F q x) v, parts (F x),
    realH_characterization (F x), fun z v => cpx_real (realH (F x) z) v,
    fun z a => ⟨full_projection (F x) z a, full_decomposition (F x) z a⟩,
    conjugate_lifts (F x), lift10_val (F x), lift01_val (F x), coordinates (F x),
    smooth_coefficients D i s hi, relative (F x), lifting10 x (F x), lifting01 x (F x),
    fun z v => ⟨almost_val (F x) z v, dol_val (F x) z v⟩,
    fun G => dependencies F G x, holomorphicGauge_iff F x⟩

end NzLean.ComplexGeometry.BundleLift

end
