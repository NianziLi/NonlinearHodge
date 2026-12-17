import ComplexFiberBundle.Geometry.HolomorphicConnections.ComplexConnections
import ComplexFiberBundle.Cohomology.Dolbeault.LocalDolbeault
import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeHolomorphicityAndCurvature
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv:2602.13838v3,
§2, Example 2.11 (ex:flat_real_nonintegrable_dbar).

The product chart identifies the total space with an open subset of ℂ × ℂ.
The second factor carries its standard complex structure. We prove flatness
on arbitrary differentiable base fields by restricting to horizontal leaves.
We use the split complexification and coordinate Dolbeault derivative of
PaperGeometry, and the complexified Lie bracket of Lemma 2.15.
Nonintegrability is witnessed directly by two smooth (0,1) fields.
-/

noncomputable section

open Filter ComplexConjugate
open Complex (I)
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.LocalDolbeault
  (dbar antiPart_apply dbar_eq_zero_of_differentiableAt)
open NzLean.ComplexGeometry.Lemma215 (bracketC)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.Example211

abbrev Point := ℂ × ℂ

def disk : Set ℂ := {s | ‖s‖ < 1}

def total : Set Point := {p | p.1 ∈ disk}

def bundleMap : Point →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ

theorem openDisk : IsOpen disk :=
  isOpen_lt continuous_norm continuous_const

theorem openTotal : IsOpen total := by
  change IsOpen (Prod.fst ⁻¹' disk : Set Point)
  exact openDisk.preimage continuous_fst

private theorem zeroMem : ((0, 0) : Point) ∈ total := by
  change ‖(0 : ℂ)‖ < 1
  simp

def denom (s : ℂ) : ℂ := 1 - s * conj s

theorem denom_normSq (s : ℂ) :
    denom s = 1 - (Complex.normSq s : ℂ) := by
  rw [denom, Complex.mul_conj]

private theorem doubleConj (z : ℂ) : conj (conj z) = z := by
  simp only [starRingEnd_apply, star_star]

private theorem denomReal (s : ℂ) : conj (denom s) = denom s := by
  unfold denom
  rw [map_sub, map_one, map_mul, doubleConj, mul_comm]

theorem denom_ne {s : ℂ} (hs : s ∈ disk) : denom s ≠ 0 := by
  change ‖s‖ < 1 at hs
  have hm : ‖s * conj s‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc
      ‖s‖ * ‖s‖ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
      _ < 1 := by simpa using hs
  intro he
  have he' : (1 : ℂ) = s * conj s := sub_eq_zero.mp he
  rw [← he', norm_one] at hm
  exact (lt_irrefl _) hm

/-- The vertical holomorphic coefficient of the (0,1) lift. -/
def B (p : Point) : ℂ := (conj p.2 - p.1 * p.2) / denom p.1

def psi (p : Point) : Point := (p.1, p.2 + conj p.1 * conj p.2)

def psiInv (p : Point) : Point := (p.1, conj (B p))

private theorem conjugateB (p : Point) :
    conj (B p) = (p.2 - conj p.1 * conj p.2) / denom p.1 := by
  unfold B
  rw [map_div₀, denomReal, map_sub, doubleConj, map_mul]

theorem inverseFormula (p : Point) :
    psiInv p = (p.1, (p.2 - conj p.1 * conj p.2) / denom p.1) := by
  unfold psiInv
  rw [conjugateB]

theorem B_psi (p : Point) (hp : p ∈ total) : B (psi p) = conj p.2 := by
  change (conj (p.2 + conj p.1 * conj p.2) -
    p.1 * (p.2 + conj p.1 * conj p.2)) / denom p.1 = conj p.2
  rw [div_eq_iff (denom_ne (s := p.1) hp)]
  simp only [map_add, map_mul, doubleConj]
  unfold denom
  ring

theorem psiInv_psi (p : Point) (hp : p ∈ total) : psiInv (psi p) = p := by
  change (p.1, conj (B (psi p))) = p
  rw [B_psi p hp, doubleConj]

theorem psi_psiInv (p : Point) (hp : p ∈ total) : psi (psiInv p) = p := by
  apply Prod.ext
  · rfl
  · change conj (B p) + conj p.1 * conj (conj (B p)) = p.2
    rw [doubleConj, conjugateB]
    unfold B
    rw [← mul_div_assoc, ← add_div, div_eq_iff (denom_ne (s := p.1) hp)]
    unfold denom
    ring

/-- Complex conjugation as a real continuous linear map. -/
def conjR : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

theorem smoothPsi : ContDiff ℝ ∞ psi := by
  change ContDiff ℝ ∞ (fun p : Point => (p.1, p.2 + conjR p.1 * conjR p.2))
  fun_prop

theorem smoothBAt (p : Point) (hp : p ∈ total) : ContDiffAt ℝ ∞ B p := by
  have hn : ContDiffAt ℝ ∞ (fun q : Point => conjR q.2 - q.1 * q.2) p := by
    fun_prop
  have hd : ContDiffAt ℝ ∞ (fun q : Point => 1 - q.1 * conjR q.1) p := by
    fun_prop
  have hne : (fun q : Point => 1 - q.1 * conjR q.1) p ≠ 0 :=
    denom_ne (s := p.1) hp
  have hi : ContDiffAt ℝ ∞ (fun q : Point => (1 - q.1 * conjR q.1)⁻¹) p :=
    hd.inv hne
  change ContDiffAt ℝ ∞ (fun q : Point =>
    (conjR q.2 - q.1 * q.2) / (1 - q.1 * conjR q.1)) p
  simp only [div_eq_mul_inv]
  exact hn.mul hi

theorem smoothPsiInvAt (p : Point) (hp : p ∈ total) :
    ContDiffAt ℝ ∞ psiInv p := by
  have hb := smoothBAt p hp
  change ContDiffAt ℝ ∞ (fun q : Point => (q.1, conjR (B q))) p
  fun_prop

/-- The real horizontal splitting sends v to (v, B times the conjugate of v). -/
def liftWith (b : ℂ) : ℂ →L[ℝ] Point :=
  (ContinuousLinearMap.id ℝ ℂ).prod (b • conjR)

def realLift (p : Point) : ℂ →L[ℝ] Point := liftWith (B p)

theorem realLift_apply (p : Point) (v : ℂ) :
    realLift p v = (v, B p * conj v) := rfl

theorem smoothRealLiftAt (p : Point) (hp : p ∈ total) :
    ContDiffAt ℝ ∞ realLift p := by
  let K : ℂ →L[ℝ] Point := (0 : ℂ →L[ℝ] ℂ).prod conjR
  have e : realLift = (fun q => liftWith 0 + B q • K) := by
    funext q
    apply ContinuousLinearMap.ext
    intro v
    change (v, B q * conj v) = (v + B q * 0, 0 * conj v + B q * conj v)
    rw [mul_zero, zero_mul, add_zero, zero_add]
  rw [e]
  have hK : ContDiffAt ℝ ∞ (fun _ : Point => K) p := contDiffAt_const
  have h0 : ContDiffAt ℝ ∞ (fun _ : Point => liftWith 0) p := contDiffAt_const
  exact h0.add ((smoothBAt p hp).smul hK)

theorem realSplitting (p : Point) (v : ℂ) :
    fderiv ℝ bundleMap p (realLift p v) = v := by
  have h : HasFDerivAt bundleMap (bundleMap.restrictScalars ℝ) p :=
    (bundleMap.restrictScalars ℝ).hasFDerivAt
  rw [h.fderiv]
  rfl

def baseIn : ℂ →L[ℝ] Point :=
  (ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)

def vertIn : ℂ →L[ℝ] Point :=
  (0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)

private theorem baseD (s w : ℂ) :
    HasFDerivAt (fun t : ℂ => (t, w)) baseIn s := by
  have e : (fun t : ℂ => (t, w)) = (fun t => baseIn t + (0, w)) := by
    funext t
    change (t, w) = (t + 0, 0 + w)
    rw [add_zero, zero_add]
  rw [e]
  exact baseIn.hasFDerivAt.add_const _

private theorem vertD (s z : ℂ) :
    HasFDerivAt (fun t : ℂ => (s, t)) vertIn z := by
  have e : (fun t : ℂ => (s, t)) = (fun t => vertIn t + (s, 0)) := by
    funext t
    change (s, t) = (0 + s, t + 0)
    rw [zero_add, add_zero]
  rw [e]
  exact vertIn.hasFDerivAt.add_const _

/-- The image of the fixed-w section through the inverse image of p. -/
def through (p : Point) (t : ℂ) : Point := psi (t, conj (B p))

private theorem throughD (p : Point) :
    HasFDerivAt (through p) (realLift p) p.1 := by
  have e : through p = (fun t => realLift p t + (0, conj (B p))) := by
    funext t
    change (t, conj (B p) + conj t * conj (conj (B p))) =
      (t + 0, B p * conj t + conj (B p))
    rw [doubleConj, add_zero, mul_comm (conj t) (B p), add_comm (conj (B p))]
  rw [e]
  exact (realLift p).hasFDerivAt.add_const _

/-- Identification with the pushforward of the trivial real connection. -/
theorem pushForward (p : Point) (v : ℂ) :
    fderiv ℝ psi (psiInv p) (v, 0) = realLift p v := by
  have hpsi : DifferentiableAt ℝ psi (psiInv p) :=
    smoothPsi.contDiffAt.differentiableAt (by simp)
  have h : HasFDerivAt (through p) ((fderiv ℝ psi (psiInv p)).comp baseIn) p.1 :=
    hpsi.hasFDerivAt.comp p.1 (baseD p.1 (conj (B p)))
  exact DFunLike.congr_fun (h.unique (throughD p)) v

def lifted (X : ℂ → ℂ) (p : Point) : Point := realLift p (X p.1)

/-- The coefficient is fixed along each pushed-forward trivial leaf. -/
private theorem liftedD (p : Point) (hp : p ∈ total) (X : ℂ → ℂ)
    (hX : DifferentiableAt ℝ X p.1) (v : ℂ) :
    fderiv ℝ (lifted X) p (realLift p v) = realLift p (fderiv ℝ X p.1 v) := by
  have hd : DifferentiableAt ℝ (lifted X) p := by
    have hf : DifferentiableAt ℝ (fun q : Point => q.1) p := by fun_prop
    exact ((smoothRealLiftAt p hp).differentiableAt (by simp)).clm_apply (hX.comp p hf)
  have hA : HasFDerivAt (lifted X) (fderiv ℝ (lifted X) p) (through p p.1) := by
    have he : through p p.1 = p := psi_psiInv p hp
    rw [he]
    exact hd.hasFDerivAt
  have eg : (lifted X ∘ through p) =ᶠ[𝓝 p.1] ((realLift p) ∘ X) := by
    have hs : p.1 ∈ disk := hp
    filter_upwards [openDisk.mem_nhds hs] with s hs'
    have hh : B (through p s) = B p :=
      (B_psi (s, conj (B p)) hs').trans (doubleConj (B p))
    change liftWith (B (through p s)) (X s) = liftWith (B p) (X s)
    rw [hh]
  have hR : HasFDerivAt (lifted X ∘ through p)
      ((realLift p).comp (fderiv ℝ X p.1)) p.1 :=
    ((realLift p).hasFDerivAt.comp p.1 hX.hasFDerivAt).congr_of_eventuallyEq eg
  exact DFunLike.congr_fun ((hA.comp p.1 (throughD p)).unique hR) v

/-- Vanishing of the real curvature on arbitrary differentiable base fields. -/
theorem flatBracket (p : Point) (hp : p ∈ total) (X Y : ℂ → ℂ)
    (hX : DifferentiableAt ℝ X p.1) (hY : DifferentiableAt ℝ Y p.1) :
    VectorField.lieBracket ℝ (lifted X) (lifted Y) p =
      realLift p (VectorField.lieBracket ℝ X Y p.1) := by
  change fderiv ℝ (lifted Y) p (realLift p (X p.1)) -
      fderiv ℝ (lifted X) p (realLift p (Y p.1)) =
    realLift p (fderiv ℝ Y p.1 (X p.1) - fderiv ℝ X p.1 (Y p.1))
  rw [liftedD p hp Y hY, liftedD p hp X hX, map_sub]

/-- Complexification in the project's holomorphic and conjugate summands.
The conjugate summand stores its underlying vector with twisted scalar action. -/
def complexLift (p : Point) :
    SplitComplexification ℂ →ₗ[ℂ] SplitComplexification Point where
  toFun a := ((a.1, B p * conj (ofConj a.2)),
    toConj (ofConj a.2, B p * conj a.1))
  map_add' a b := by
    change ((a.1 + b.1, B p * conj (ofConj a.2 + ofConj b.2)),
      (ofConj a.2 + ofConj b.2, B p * conj (a.1 + b.1))) =
      ((a.1 + b.1, B p * conj (ofConj a.2) + B p * conj (ofConj b.2)),
       (ofConj a.2 + ofConj b.2, B p * conj a.1 + B p * conj b.1))
    simp only [map_add, mul_add]
  map_smul' c a := by
    change ((c * a.1, B p * conj (conj c * ofConj a.2)),
      (conj c * ofConj a.2, B p * conj (c * a.1))) =
      ((c * a.1, c * (B p * conj (ofConj a.2))),
       (conj c * ofConj a.2, conj c * (B p * conj a.1)))
    simp only [map_mul, doubleConj]
    rw [mul_left_comm (B p) c, mul_left_comm (B p) (conj c)]

/-- Coefficients in the ordered coordinate pairs (∂s, ∂z) and (∂s̄, ∂z̄). -/
def coordinates (Z : SplitComplexification Point) : Point × Point :=
  (Z.1, (conj (ofConj Z.2).1, conj (ofConj Z.2).2))

theorem lift_s (p : Point) :
    coordinates (complexLift p (1, 0)) = ((1, 0), (0, conj (B p))) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change B p * conj (0 : ℂ) = (0 : ℂ)
      rw [map_zero, mul_zero]
  · apply Prod.ext
    · change conj (0 : ℂ) = (0 : ℂ)
      exact map_zero (starRingEnd ℂ)
    · change conj (B p * conj (1 : ℂ)) = conj (B p)
      rw [map_one, mul_one]

theorem lift_bar_s (p : Point) :
    coordinates (complexLift p (0, toConj (1 : ℂ))) = ((0, B p), (1, 0)) := by
  change ((0, B p * conj 1), (conj 1, conj (B p * conj 0))) =
    ((0, B p), (1, 0))
  simp

/-- The real-linear fiber coefficient, including its entire real derivative. -/
def fiberLinear (s : ℂ) : ℂ →L[ℝ] ℂ :=
  (denom s)⁻¹ • (conjR - s • ContinuousLinearMap.id ℝ ℂ)

theorem fiberLinear_apply (s z : ℂ) : fiberLinear s z = B (s, z) := by
  change (denom s)⁻¹ * (conj z - s * z) = (conj z - s * z) / denom s
  rw [div_eq_mul_inv, mul_comm]

private theorem dbarExpansion (s z : ℂ) :
    dbar (fun w : ℂ => B (s, w)) z 1 =
      (2 : ℂ)⁻¹ * (fiberLinear s 1 + I * fiberLinear s I) := by
  have he : (fun w : ℂ => B (s, w)) = ⇑(fiberLinear s) :=
    funext fun w => (fiberLinear_apply s w).symm
  have hd : HasFDerivAt (fun w : ℂ => B (s, w)) (fiberLinear s) z := by
    rw [he]
    exact (fiberLinear s).hasFDerivAt
  rw [dbar, hd.fderiv, antiPart_apply]
  simp only [smul_eq_mul, mul_one]

/-- The mixed Wirtinger derivative ∂B/∂z̄. -/
theorem dbarValue (s z : ℂ) :
    dbar (fun w : ℂ => B (s, w)) z 1 = (denom s)⁻¹ := by
  rw [dbarExpansion]
  simp only [fiberLinear_apply, B, map_one, mul_one, Complex.conj_I, div_eq_mul_inv]
  have hi : I * (-I - s * I) = 1 + s := by
    rw [mul_sub, mul_neg, Complex.I_mul_I, neg_neg, mul_left_comm I s I,
      Complex.I_mul_I, mul_neg_one, sub_neg_eq_add]
  rw [← mul_assoc I (-I - s * I), hi, ← add_mul]
  rw [show 1 - s + (1 + s) = (2 : ℂ) by ring, ← mul_assoc,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_mul]

theorem dbarNonzero (p : Point) (hp : p ∈ total) :
    dbar (fun w : ℂ => B (p.1, w)) p.2 1 ≠ 0 := by
  rw [dbarValue]
  exact inv_ne_zero (denom_ne (s := p.1) hp)

/-- The mixed relative holomorphy test in the adapted product chart.
The vertical (1,0) coefficient of every antiholomorphic base lift must
be holomorphic in the fiber coordinate. -/
def Mixed01 (L : Point → SplitComplexification ℂ →ₗ[ℂ] SplitComplexification Point) :
    Prop :=
  ∀ p ∈ total, ∀ a : Conj ℂ,
    DifferentiableAt ℂ (fun w : ℂ => (L (p.1, w) (0, a)).1.2) p.2

theorem notMixed : ¬ Mixed01 complexLift := by
  intro h
  have hd := h (0, 0) zeroMem (toConj (1 : ℂ))
  change DifferentiableAt ℂ (fun w : ℂ => B (0, w) * conj 1) (0 : ℂ) at hd
  simp only [map_one, mul_one] at hd
  exact dbarNonzero (0, 0) zeroMem
    (DFunLike.congr_fun (dbar_eq_zero_of_differentiableAt hd) (1 : ℂ))

/-- Quotient by the vertical antiholomorphic line in product coordinates. -/
def erase01 : SplitComplexification Point →ₗ[ℂ] (Point × Conj ℂ) :=
  (LinearMap.id : Point →ₗ[ℂ] Point).prodMap (conjMap bundleMap.toLinearMap)

theorem erase01_surjective : Function.Surjective erase01 := by
  intro u
  exact ⟨(u.1, toConj (ofConj u.2, (0 : ℂ))), rfl⟩

theorem erase01_kernel (Z : SplitComplexification Point) :
    erase01 Z = 0 ↔ Z.1 = 0 ∧ (ofConj Z.2).1 = 0 := by
  change (Z.1, (ofConj Z.2).1) = ((0 : Point), (0 : ℂ)) ↔ _
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · intro h
    exact Prod.ext h.1 h.2

/-- The induced quotient-valued Dolbeault splitting. -/
def induced (p : Point) : Conj ℂ →ₗ[ℂ] (Point × Conj ℂ) :=
  erase01.comp ((complexLift p).comp (LinearMap.inr ℂ ℂ (Conj ℂ)))

/-- Convert the real and imaginary parts used by bracketC to split coordinates. -/
def splitVector (P : Point × Point) : SplitComplexification Point :=
  (P.1 + I • P.2, toConj (P.1 - I • P.2))

/-- The (0,1) tangent distribution is the inverse image of the graph of D. -/
def In01 (D : Point → Conj ℂ →ₗ[ℂ] (Point × Conj ℂ))
    (p : Point) (P : Point × Point) : Prop :=
  erase01 (splitVector P) = D p (erase01 (splitVector P)).2

/-- Involutivity on every open subset, using the complexified real Lie bracket. -/
def Integrable01 (D : Point → Conj ℂ →ₗ[ℂ] (Point × Conj ℂ)) : Prop :=
  ∀ U : Set Point, IsOpen U → U ⊆ total →
    ∀ X Y : Point → Point × Point,
      ContDiffOn ℝ ∞ X U → ContDiffOn ℝ ∞ Y U →
      (∀ p ∈ U, In01 D p (X p)) → (∀ p ∈ U, In01 D p (Y p)) →
      ∀ p ∈ U, In01 D p (bracketC X Y p)

def hField (u : ℂ) (p : Point) : Point := realLift p u

def vField (u : ℂ) (_ : Point) : Point := (0, u)

/-- Twice the lifted antiholomorphic base coordinate field. -/
def H01 (p : Point) : Point × Point := (hField 1 p, hField I p)

/-- Twice the vertical antiholomorphic coordinate field. -/
def V01 (p : Point) : Point × Point := (vField 1 p, vField I p)

private theorem smoothHField (p : Point) (hp : p ∈ total) (u : ℂ) :
    ContDiffAt ℝ ∞ (hField u) p := by
  have hb := smoothBAt p hp
  change ContDiffAt ℝ ∞ (fun q : Point => (u, B q * conj u)) p
  fun_prop

private theorem horizontal_in01 (p : Point) : In01 induced p (H01 p) := by
  have he : splitVector (H01 p) = complexLift p (0, toConj ((1 : ℂ) + 1)) := by
    change ((1 + I * I, B p * conj 1 + I * (B p * conj I)),
      (1 - I * I, B p * conj 1 - I * (B p * conj I))) =
      ((0, B p * conj (1 + 1)), (1 + 1, B p * conj 0))
    have hi : I * (B p * conj I) = B p := by
      rw [mul_left_comm I (B p), Complex.conj_I, mul_neg, Complex.I_mul_I,
        neg_neg, mul_one]
    rw [hi, Complex.I_mul_I]
    simp only [map_add, map_one, map_zero, mul_add, mul_one, mul_zero,
      add_neg_cancel, sub_self, sub_neg_eq_add]
  unfold In01
  rw [he]
  rfl

private theorem vertical_in01 (p : Point) : In01 induced p (V01 p) := by
  have he : splitVector (V01 p) = (0, toConj ((0, 1 + 1) : Point)) := by
    change ((0 + I * 0, 1 + I * I), (0 - I * 0, 1 - I * I)) =
      (((0, 0) : Point), ((0, 1 + 1) : Point))
    simp only [mul_zero, add_zero, sub_zero, Complex.I_mul_I,
      add_neg_cancel, sub_neg_eq_add]
  unfold In01
  rw [he]
  change (0 : Point × Conj ℂ) = induced p (0 : Conj ℂ)
  exact (map_zero (induced p)).symm

/-- Bracketing a horizontal field with a fixed vertical field differentiates
its coefficient along the actual fiber inclusion. -/
private theorem verticalHorizontal (p : Point) (hp : p ∈ total) (a b : ℂ) :
    VectorField.lieBracket ℝ (vField a) (hField b) p =
      (0, conj b * fiberLinear p.1 a) := by
  let row : ℂ → Point := fun w => (p.1, w)
  let T : ℂ →L[ℝ] Point := (0 : ℂ →L[ℝ] ℂ).prod (conj b • fiberLinear p.1)
  have he : hField b ∘ row = (fun w => T w + (b, 0)) := by
    funext w
    change (b, B (p.1, w) * conj b) = (0 + b, conj b * fiberLinear p.1 w + 0)
    rw [zero_add, add_zero, fiberLinear_apply, mul_comm]
  have hT : HasFDerivAt (hField b ∘ row) T p.2 := by
    rw [he]
    exact T.hasFDerivAt.add_const _
  have hr : HasFDerivAt row vertIn p.2 := vertD p.1 p.2
  have hm : DifferentiableAt ℝ (hField b) (row p.2) :=
    (smoothHField p hp b).differentiableAt (by simp)
  have hh : fderiv ℝ (hField b) p (0, a) = (0, conj b * fiberLinear p.1 a) :=
    DFunLike.congr_fun ((hm.hasFDerivAt.comp p.2 hr).unique hT) a
  change fderiv ℝ (hField b) p (0, a) -
    fderiv ℝ (fun _ : Point => ((0, a) : Point)) p (hField b p) = _
  rw [hh, (hasFDerivAt_const (𝕜 := ℝ) ((0, a) : Point) p).fderiv]
  exact sub_zero _

/-- The holomorphic vertical component of [V01,H01] detects exactly the
mixed Dolbeault derivative. Membership would force that derivative to vanish. -/
theorem bracketFailure (p : Point) (hp : p ∈ total) :
    ¬ In01 induced p (bracketC V01 H01 p) := by
  let x := fiberLinear p.1 1
  let y := fiberLinear p.1 I
  have he : bracketC V01 H01 p =
      (((0, conj 1 * x) : Point) - (0, conj I * y),
       ((0, conj I * x) : Point) + (0, conj 1 * y)) := by
    change (VectorField.lieBracket ℝ (vField 1) (hField 1) p -
      VectorField.lieBracket ℝ (vField I) (hField I) p,
      VectorField.lieBracket ℝ (vField 1) (hField I) p +
      VectorField.lieBracket ℝ (vField I) (hField 1) p) = _
    rw [verticalHorizontal p hp 1 1, verticalHorizontal p hp I I,
      verticalHorizontal p hp 1 I, verticalHorizontal p hp I 1]
  intro h
  unfold In01 at h
  rw [he] at h
  have hv := congrArg (fun z : Point × Conj ℂ => z.1.2) h
  change (conj 1 * x - conj I * y) + I * (conj I * x + conj 1 * y) =
    B p * conj ((0 - 0) - I * (0 + 0)) at hv
  simp only [map_one, one_mul, Complex.conj_I, neg_mul, sub_neg_eq_add,
    add_zero, sub_zero, mul_zero, map_zero] at hv
  have hi : I * (-(I * x)) = x := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  rw [mul_add, hi] at hv
  have hz : (2 : ℂ) * (x + I * y) = 0 := by
    rw [two_mul]
    exact hv
  have hzero : x + I * y = 0 := (mul_eq_zero.mp hz).resolve_left two_ne_zero
  apply dbarNonzero p hp
  rw [dbarExpansion]
  change (2 : ℂ)⁻¹ * (x + I * y) = 0
  rw [hzero, mul_zero]

theorem notIntegrable : ¬ Integrable01 induced := by
  intro h
  have hH : ContDiffOn ℝ ∞ H01 total := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    have h1 := smoothHField p hp 1
    have hI := smoothHField p hp I
    unfold H01
    fun_prop
  have hV : ContDiffOn ℝ ∞ V01 total := by
    change ContDiffOn ℝ ∞ (fun _ : Point => (((0, 1), (0, I)) : Point × Point)) total
    fun_prop
  apply bracketFailure (0, 0) zeroMem
  exact h total openTotal (by intro q hq; exact hq) V01 H01 hV hH
    (fun q _ => vertical_in01 q) (fun q _ => horizontal_in01 q) (0, 0) zeroMem

/-- Example 2.11. The displayed smooth bundle diffeomorphism and its inverse
produce a smooth flat real splitting. Its complexification has the two stated
horizontal coordinate lifts. The nonzero mixed derivative obstructs both
mixed relative holomorphy and involutivity of the induced distribution. -/
theorem flatRealNonintegrableDbar :
    IsOpen disk ∧ IsOpen total ∧
    (∀ s : ℂ, denom s = 1 - (Complex.normSq s : ℂ)) ∧
    Set.MapsTo psi total total ∧ Set.MapsTo psiInv total total ∧
    ContDiffOn ℝ ∞ psi total ∧ ContDiffOn ℝ ∞ psiInv total ∧
    (∀ p ∈ total,
      bundleMap (psi p) = bundleMap p ∧
      psiInv p = (p.1, (p.2 - conj p.1 * conj p.2) / denom p.1) ∧
      psiInv (psi p) = p ∧ psi (psiInv p) = p) ∧
    ContDiffOn ℝ ∞ realLift total ∧ ContDiffOn ℝ ∞ B total ∧
    (∀ p ∈ total, ∀ u : ℂ,
      fderiv ℝ bundleMap p (realLift p u) = u ∧
      fderiv ℝ psi (psiInv p) (u, 0) = realLift p u) ∧
    (∀ p ∈ total, ∀ X Y : ℂ → ℂ,
      DifferentiableAt ℝ X p.1 → DifferentiableAt ℝ Y p.1 →
      VectorField.lieBracket ℝ (lifted X) (lifted Y) p =
        realLift p (VectorField.lieBracket ℝ X Y p.1)) ∧
    (∀ p ∈ total,
      (∀ u : SplitComplexification ℂ,
        projection bundleMap.toLinearMap (complexLift p u) = u) ∧
      (∀ v : ℂ, complexLift p (v, toConj v) =
        (realLift p v, toConj (realLift p v))) ∧
      coordinates (complexLift p (1, 0)) = ((1, 0), (0, conj (B p))) ∧
      coordinates (complexLift p (0, toConj (1 : ℂ))) = ((0, B p), (1, 0)) ∧
      (∀ a : Conj ℂ, induced p a = ((0, B p * conj (ofConj a)), a)) ∧
      dbar (fun w : ℂ => B (p.1, w)) p.2 1 = (denom p.1)⁻¹ ∧
      (denom p.1)⁻¹ ≠ 0) ∧
    ¬ Mixed01 complexLift ∧ ¬ Integrable01 induced := by
  refine ⟨openDisk, openTotal, denom_normSq, ?_, ?_, smoothPsi.contDiffOn,
    ?_, ?_, ?_, ?_, ?_, flatBracket, ?_, notMixed, notIntegrable⟩
  · intro p hp
    exact hp
  · intro p hp
    exact hp
  · intro p hp
    exact (smoothPsiInvAt p hp).contDiffWithinAt
  · intro p hp
    exact ⟨rfl, inverseFormula p, psiInv_psi p hp, psi_psiInv p hp⟩
  · intro p hp
    exact (smoothRealLiftAt p hp).contDiffWithinAt
  · intro p hp
    exact (smoothBAt p hp).contDiffWithinAt
  · intro p _ u
    exact ⟨realSplitting p u, pushForward p u⟩
  · intro p hp
    exact ⟨fun _ => rfl, fun _ => rfl, lift_s p, lift_bar_s p, fun _ => rfl,
      dbarValue p.1 p.2, inv_ne_zero (denom_ne (s := p.1) hp)⟩

end NzLean.ComplexGeometry.Example211

end
