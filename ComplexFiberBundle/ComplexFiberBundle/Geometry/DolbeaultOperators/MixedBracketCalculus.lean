import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultOperator
import ComplexFiberBundle.Geometry.DolbeaultOperators.SmoothGluingOfInducingLifts

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Topology
open scoped Manifold ContDiff TensorProduct
open Complex (I I_mul_I)
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry.AdaptedLifts

namespace NzLean.ComplexGeometry.MixedBracketTensor

/-
Li–Sheng, arXiv:2602.13838v3, §2, Connections, proof of Lemma 2.9,
line 535. This is the normal mixed bracket construction used in the
lifting condition. We use the quotient operators and their representatives
from SmoothGluingOfInducingLifts. The bundle and its operator are presented
in adapted charts. The overlap condition on the operator is the change of
frame of its (0,1)-planes. The bracket change of frame is proved below.

The complex tangent is the split complexification. The two real components
of a complexified vector are recovered using readReal, including its factor
of two. All derivatives of coefficient functions are real Fréchet derivatives.
-/

universe u v

abbrev Tang (n m : ℕ) := SplitComplexification (TVec n m)
abbrev Base01 (n : ℕ) := Conj (BVec n)

variable {n m : ℕ}

def realC (z : Tang n m) : TVec n m := (2 : ℝ)⁻¹ • readReal z

def imagC (z : Tang n m) : TVec n m := realC ((-I) • z)

lemma realC_formula (z : Tang n m) :
    realC z = (2 : ℝ)⁻¹ • (z.1 + ofConj z.2) := rfl

lemma imagC_formula (z : Tang n m) :
    imagC z = (2 : ℝ)⁻¹ • ((-I) • z.1 + I • ofConj z.2) := by
  change (2 : ℝ)⁻¹ • ((-I) • z.1 + ofConj ((-I) • z.2)) = _
  rw [ofConj_smul, map_neg, show starRingEnd ℂ I = -I from Complex.conj_I,
    neg_neg]

lemma realC_add (z w : Tang n m) : realC (z + w) = realC z + realC w := by
  unfold realC
  rw [map_add, smul_add]

lemma imagC_add (z w : Tang n m) : imagC (z + w) = imagC z + imagC w := by
  unfold imagC
  rw [smul_add, realC_add]

lemma realC_I (z : Tang n m) : realC (I • z) = -imagC z := by
  unfold imagC realC
  rw [neg_smul, map_neg, smul_neg, neg_neg]

lemma imagC_I (z : Tang n m) : imagC (I • z) = realC z := by
  unfold imagC
  rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

lemma realC_scale (r : ℝ) (z : Tang n m) :
    realC ((r : ℂ) • z) = r • realC z := by
  unfold realC
  rw [readReal_weight, smul_comm]

lemma imagC_scale (r : ℝ) (z : Tang n m) :
    imagC ((r : ℂ) • z) = r • imagC z := by
  unfold imagC
  rw [smul_comm (-I) (r : ℂ), realC_scale]

lemma real_weight (r : ℝ) (w : TVec n m) : (r : ℂ) • w = r • w := by
  have h := readReal_weight r ((w, 0) : Tang n m)
  change (r : ℂ) • w + ofConj ((r : ℂ) • (0 : Conj (TVec n m))) =
    r • (w + 0) at h
  rw [smul_zero] at h
  change (r : ℂ) • w + 0 = r • (w + 0) at h
  simpa only [add_zero] using h

lemma average_same (w : TVec n m) : (2 : ℝ)⁻¹ • (w + w) = w := by
  rw [← two_smul ℝ w, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

lemma recover (z : Tang n m) :
    z.1 = realC z + I • imagC z ∧ ofConj z.2 = realC z - I • imagC z := by
  have e : I • imagC z = (2 : ℝ)⁻¹ • (z.1 - ofConj z.2) := by
    rw [imagC_formula, smul_comm I ((2 : ℝ)⁻¹), smul_add]
    simp only [neg_smul, smul_neg, smul_smul, I_mul_I, one_smul, neg_neg,
      sub_eq_add_neg]
  rw [realC_formula, e]
  constructor
  · rw [← smul_add, show z.1 + ofConj z.2 + (z.1 - ofConj z.2) =
        z.1 + z.1 by abel, average_same]
  · rw [← smul_sub, show z.1 + ofConj z.2 - (z.1 - ofConj z.2) =
        ofConj z.2 + ofConj z.2 by abel, average_same]

lemma tang_ext {z w : Tang n m} (hr : realC z = realC w)
    (hi : imagC z = imagC w) : z = w := by
  apply Prod.ext
  · rw [(recover z).1, (recover w).1, hr, hi]
  · have h : ofConj z.2 = ofConj w.2 := by
      rw [(recover z).2, (recover w).2, hr, hi]
    exact congrArg (fun a : TVec n m => toConj a) h

lemma scalar_parts {F : Type} [AddCommGroup F] [Module ℂ F] (c : ℂ) (w : F) :
    c • w = (c.re : ℂ) • w + (c.im : ℂ) • (I • w) := by
  rw [smul_smul, ← add_smul, Complex.re_add_im]

/-- Complex-linear extension of a real-linear action. -/
def extendReal {F : Type} [AddCommGroup F] [Module ℂ F]
    (l : TVec n m →+ F)
    (hl : ∀ (r : ℝ) w, l (r • w) = (r : ℂ) • l w) : Tang n m →ₗ[ℂ] F := by
  let W : Tang n m → F := fun z => l (realC z) + I • l (imagC z)
  have ha (z w : Tang n m) : W (z + w) = W z + W w := by
    dsimp only [W]
    simp only [realC_add, imagC_add, map_add, smul_add]
    abel
  have hr (r : ℝ) (z : Tang n m) : W ((r : ℂ) • z) = (r : ℂ) • W z := by
    dsimp only [W]
    rw [realC_scale, imagC_scale, hl, hl, smul_add, smul_comm I (r : ℂ)]
  have hi (z : Tang n m) : W (I • z) = I • W z := by
    dsimp only [W]
    rw [realC_I, imagC_I, map_neg, smul_add, smul_smul, I_mul_I,
      neg_one_smul, add_comm]
  refine { toFun := W, map_add' := ha, map_smul' := ?_ }
  intro c z
  change W (c • z) = c • W z
  rw [scalar_parts c z, scalar_parts c (W z), ha, hr, hr, hi]

def diagonal (K : TVec n m →L[ℝ] TVec n m) : TVec n m →+ Tang n m where
  toFun w := (K w, toConj (K w))
  map_zero' := by
    change (K 0, toConj (K 0)) = (0 : Tang n m)
    rw [map_zero] <;> rfl
  map_add' w v := by
    change (K (w + v), toConj (K (w + v))) =
      ((K w, toConj (K w)) : Tang n m) + (K v, toConj (K v))
    rw [map_add] <;> rfl

/-- Complexification of a real coordinate Jacobian. -/
def push (K : TVec n m →L[ℝ] TVec n m) : Tang n m →ₗ[ℂ] Tang n m :=
  extendReal (diagonal K) (by
    intro r w
    change (K (r • w), toConj (K (r • w))) =
      ((r : ℂ) • K w, (r : ℂ) • toConj (K w))
    rw [map_smul, conj_real, real_weight r (K w)])

lemma push_apply (K : TVec n m →L[ℝ] TVec n m) (z : Tang n m) :
    push K z = diagonal K (realC z) + I • diagonal K (imagC z) := rfl

lemma real_diagonal (K : TVec n m →L[ℝ] TVec n m) (w : TVec n m) :
    realC (diagonal K w) = K w := average_same (K w)

lemma imag_diagonal (K : TVec n m →L[ℝ] TVec n m) (w : TVec n m) :
    imagC (diagonal K w) = 0 := by
  rw [imagC_formula]
  change (2 : ℝ)⁻¹ • ((-I) • K w + I • K w) = 0
  rw [neg_smul, neg_add_cancel, smul_zero]

lemma real_push (K : TVec n m →L[ℝ] TVec n m) (z : Tang n m) :
    realC (push K z) = K (realC z) := by
  rw [push_apply, realC_add, realC_I, real_diagonal, imag_diagonal,
    neg_zero, add_zero]

lemma imag_push (K : TVec n m →L[ℝ] TVec n m) (z : Tang n m) :
    imagC (push K z) = K (imagC z) := by
  rw [push_apply, imagC_add, imagC_I, imag_diagonal, real_diagonal, zero_add]

def complexAction (K : TVec n m →L[ℝ] TVec n m) : Tang n m →ₗ[ℂ] TVec n m :=
  extendReal K.toLinearMap.toAddMonoidHom (by
    intro r w
    change K (r • w) = (r : ℂ) • K w
    rw [map_smul, real_weight])

lemma complexAction_apply (K : TVec n m →L[ℝ] TVec n m) (a : Tang n m) :
    complexAction K a = K (realC a) + I • K (imagC a) := rfl

/- The local complex Lie bracket is the complex-linear extension of
ordinary directional differentiation, with the order [A,Y] = A(Y)-Y(A). -/

def dRealField (Z : TVec n m → Tang n m) (p w : TVec n m) : Tang n m :=
  (fderiv ℝ (fun t => (Z t).1) p w,
    toConj (fderiv ℝ (fun t => ofConj (Z t).2) p w))

def dField (Z : TVec n m → Tang n m) (p : TVec n m) (a : Tang n m) : Tang n m :=
  dRealField Z p (realC a) + I • dRealField Z p (imagC a)

def lieC (A Y : TVec n m → Tang n m) (p : TVec n m) : Tang n m :=
  dField Y p (A p) - dField A p (Y p)

def FieldSmooth (Z : TVec n m → Tang n m) (p : TVec n m) : Prop :=
  ContDiffAt ℝ ∞ (fun t => (Z t).1) p ∧
  ContDiffAt ℝ ∞ (fun t => ofConj (Z t).2) p

section Calculus

variable {p : TVec n m} {Z W A Y : TVec n m → Tang n m}
  {g : TVec n m → TVec n m}

lemma smooth_fixed (z : Tang n m) : FieldSmooth (fun _ => z) p :=
  ⟨contDiffAt_const, contDiffAt_const⟩

lemma smooth_scalar (c : ℂ) {b : TVec n m → TVec n m}
    (h : ContDiffAt ℝ ∞ b p) : ContDiffAt ℝ ∞ (fun t => c • b t) p :=
  (show ContDiffAt ℝ ∞ (fun _ : TVec n m => c) p from contDiffAt_const).smul h

lemma smooth_half {b : TVec n m → TVec n m} (h : ContDiffAt ℝ ∞ b p) :
    ContDiffAt ℝ ∞ (fun t => (2 : ℝ)⁻¹ • b t) p :=
  (show ContDiffAt ℝ ∞ (fun _ : TVec n m => (2 : ℝ)⁻¹) p from
    contDiffAt_const).smul h

lemma FieldSmooth.plus (h : FieldSmooth Z p) (k : FieldSmooth W p) :
    FieldSmooth (fun t => Z t + W t) p := ⟨h.1.add k.1, h.2.add k.2⟩

lemma FieldSmooth.minus (h : FieldSmooth Z p) (k : FieldSmooth W p) :
    FieldSmooth (fun t => Z t - W t) p := ⟨h.1.sub k.1, h.2.sub k.2⟩

lemma FieldSmooth.timesI (h : FieldSmooth Z p) :
    FieldSmooth (fun t => I • Z t) p := by
  refine ⟨smooth_scalar I h.1, ?_⟩
  have e : (fun t => ofConj ((I • Z t).2)) =
      (fun t => (-I) • ofConj (Z t).2) := by
    funext t
    change ofConj (I • (Z t).2) = _
    rw [ofConj_smul, show starRingEnd ℂ I = -I from Complex.conj_I]
  rw [e]
  exact smooth_scalar (-I) h.2

lemma FieldSmooth.realPart (h : FieldSmooth Z p) :
    ContDiffAt ℝ ∞ (fun t => realC (Z t)) p := smooth_half (h.1.add h.2)

lemma FieldSmooth.imagPart (h : FieldSmooth Z p) :
    ContDiffAt ℝ ∞ (fun t => imagC (Z t)) p := by
  rw [show (fun t => imagC (Z t)) =
    (fun t => (2 : ℝ)⁻¹ • ((-I) • (Z t).1 + I • ofConj (Z t).2)) from
      funext fun t => imagC_formula (Z t)]
  exact smooth_half ((smooth_scalar (-I) h.1).add (smooth_scalar I h.2))

lemma FieldSmooth.comp (h : FieldSmooth Z (g p)) (hg : ContDiffAt ℝ ∞ g p) :
    FieldSmooth (fun t => Z (g t)) p := ⟨h.1.comp p hg, h.2.comp p hg⟩

lemma smooth_derivative (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fderiv ℝ g) p := hg.fderiv_right (by simp)

lemma FieldSmooth.along (h : FieldSmooth Z p) {b : TVec n m → TVec n m}
    (hb : ContDiffAt ℝ ∞ b p) : FieldSmooth (fun t => dRealField Z t (b t)) p :=
  ⟨(smooth_derivative h.1).clm_apply hb, (smooth_derivative h.2).clm_apply hb⟩

lemma smooth_bracket (ha : FieldSmooth A p) (hy : FieldSmooth Y p) :
    FieldSmooth (lieC A Y) p :=
  ((hy.along ha.realPart).plus (hy.along ha.imagPart).timesI).minus
    ((ha.along hy.realPart).plus (ha.along hy.imagPart).timesI)

lemma smooth_push (hg : ContDiffAt ℝ ∞ g p) (hz : FieldSmooth Z p) :
    FieldSmooth (fun t => push (fderiv ℝ g t) (Z t)) p := by
  have aux (b : TVec n m → TVec n m) (hb : ContDiffAt ℝ ∞ b p) :
      FieldSmooth (fun t => diagonal (fderiv ℝ g t) (b t)) p :=
    ⟨(smooth_derivative hg).clm_apply hb, (smooth_derivative hg).clm_apply hb⟩
  exact (aux _ hz.realPart).plus (aux _ hz.imagPart).timesI

lemma real_dRealField (hz : FieldSmooth Z p) (w : TVec n m) :
    realC (dRealField Z p w) = fderiv ℝ (fun t => realC (Z t)) p w := by
  have h₁ := (hz.1.differentiableAt (by simp)).hasFDerivAt
  have h₂ := (hz.2.differentiableAt (by simp)).hasFDerivAt
  exact (DFunLike.congr_fun (((h₁.add h₂).const_smul ((2 : ℝ)⁻¹)).fderiv) w).symm

lemma imag_dRealField (hz : FieldSmooth Z p) (w : TVec n m) :
    imagC (dRealField Z p w) = fderiv ℝ (fun t => imagC (Z t)) p w := by
  have h₁ := (hz.1.differentiableAt (by simp)).hasFDerivAt
  have h₂ := (hz.2.differentiableAt (by simp)).hasFDerivAt
  rw [imagC_formula (dRealField Z p w), show (fun t => imagC (Z t)) =
    (fun t => (2 : ℝ)⁻¹ • ((-I) • (Z t).1 + I • ofConj (Z t).2)) from
      funext fun t => imagC_formula (Z t)]
  have h := (((h₁.const_smul (-I)).add (h₂.const_smul I)).const_smul ((2 : ℝ)⁻¹)).fderiv
  exact (DFunLike.congr_fun h w).symm

lemma eval_derivative {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {K : TVec n m → U →L[ℝ] TVec n m} {b : TVec n m → U}
    (hk : ContDiffAt ℝ ∞ K p) (hb : ContDiffAt ℝ ∞ b p) (w : TVec n m) :
    fderiv ℝ (fun t => K t (b t)) p w =
      fderiv ℝ K p w (b p) + K p (fderiv ℝ b p w) := by
  have h := ((hk.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hb.differentiableAt (by simp)).hasFDerivAt).fderiv
  have e := DFunLike.congr_fun h w
  first
  | exact e
  | rw [add_comm]
    exact e

lemma fixed_derivative {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (b : U) (x : TVec n m) : fderiv ℝ (fun _ : TVec n m => b) x = 0 := by
  simp

lemma chain_evaluation {a b : TVec n m → TVec n m}
    (hg : ContDiffAt ℝ ∞ g p) (ha : ContDiffAt ℝ ∞ a p)
    (hb : ContDiffAt ℝ ∞ b (g p))
    (he : ∀ᶠ t in 𝓝 p, b (g t) = fderiv ℝ g t (a t)) (w : TVec n m) :
    fderiv ℝ b (g p) (fderiv ℝ g p w) =
      fderiv ℝ (fderiv ℝ g) p w (a p) + fderiv ℝ g p (fderiv ℝ a p w) := by
  have e : fderiv ℝ (fun t => b (g t)) p w =
      fderiv ℝ b (g p) (fderiv ℝ g p w) :=
    DFunLike.congr_fun (((hb.differentiableAt (by simp)).hasFDerivAt.comp p
      (hg.differentiableAt (by simp)).hasFDerivAt).fderiv) w
  have h : (fun t => b (g t)) =ᶠ[𝓝 p] (fun t => fderiv ℝ g t (a t)) := he
  rw [← e, h.fderiv_eq]
  exact eval_derivative (smooth_derivative hg) ha w

lemma dRealField_change (hg : ContDiffAt ℝ ∞ g p) (hz : FieldSmooth Z p)
    (hw : FieldSmooth W (g p))
    (he : ∀ᶠ t in 𝓝 p, W (g t) = push (fderiv ℝ g t) (Z t)) (w : TVec n m) :
    dRealField W (g p) (fderiv ℝ g p w) =
      push (fderiv ℝ (fderiv ℝ g) p w) (Z p) +
      push (fderiv ℝ g p) (dRealField Z p w) := by
  apply tang_ext
  · rw [real_dRealField hw, realC_add, real_push, real_push, real_dRealField hz]
    refine chain_evaluation hg hz.realPart hw.realPart ?_ w
    exact he.mono fun t ht => (congrArg realC ht).trans (real_push _ _)
  · rw [imag_dRealField hw, imagC_add, imag_push, imag_push, imag_dRealField hz]
    refine chain_evaluation hg hz.imagPart hw.imagPart ?_ w
    exact he.mono fun t ht => (congrArg imagC ht).trans (imag_push _ _)

def secondTerm (g : TVec n m → TVec n m) (p : TVec n m) (a b : Tang n m) :
    Tang n m :=
  push (fderiv ℝ (fderiv ℝ g) p (realC a)) b +
    I • push (fderiv ℝ (fderiv ℝ g) p (imagC a)) b

lemma secondTerm_symm (hg : ContDiffAt ℝ ∞ g p) (a b : Tang n m) :
    secondTerm g p a b = secondTerm g p b a := by
  have hs : ∀ r s : TVec n m, fderiv ℝ (fderiv ℝ g) p r s =
      fderiv ℝ (fderiv ℝ g) p s r := hg.isSymmSndFDerivAt (by simp)
  apply tang_ext
  · simp only [secondTerm, realC_add, realC_I, real_push, imag_push]
    rw [hs (realC a) (realC b), hs (imagC a) (imagC b)]
  · simp only [secondTerm, imagC_add, imagC_I, real_push, imag_push]
    rw [hs (realC a) (imagC b), hs (imagC a) (realC b), add_comm]

lemma dField_change (hg : ContDiffAt ℝ ∞ g p) (hz : FieldSmooth Z p)
    (hw : FieldSmooth W (g p))
    (he : ∀ᶠ t in 𝓝 p, W (g t) = push (fderiv ℝ g t) (Z t)) (a : Tang n m) :
    dField W (g p) (push (fderiv ℝ g p) a) =
      secondTerm g p a (Z p) + push (fderiv ℝ g p) (dField Z p a) := by
  simp only [dField, real_push, imag_push, dRealField_change hg hz hw he,
    secondTerm, smul_add, map_add, map_smul]
  abel

/-- The second derivatives of a coordinate change cancel in the bracket. -/
lemma lieC_change {A' Y' : TVec n m → Tang n m}
    (hg : ContDiffAt ℝ ∞ g p) (ha : FieldSmooth A p) (hy : FieldSmooth Y p)
    (ha' : FieldSmooth A' (g p)) (hy' : FieldSmooth Y' (g p))
    (ea : ∀ᶠ t in 𝓝 p, A' (g t) = push (fderiv ℝ g t) (A t))
    (ey : ∀ᶠ t in 𝓝 p, Y' (g t) = push (fderiv ℝ g t) (Y t)) :
    lieC A' Y' (g p) = push (fderiv ℝ g p) (lieC A Y p) := by
  unfold lieC
  rw [ea.self_of_nhds, ey.self_of_nhds, dField_change hg hy hy' ey,
    dField_change hg ha ha' ea, secondTerm_symm hg (A p) (Y p), map_sub]
  abel

end Calculus

/- The quotient by the conjugate vertical bundle remembers precisely the
first component and the conjugate base component. The inverse image of the
operator graph is its (0,1)-plane. -/

def front : Tang n m →ₗ[ℂ] TVec n m :=
  LinearMap.fst ℂ (TVec n m) (Conj (TVec n m))

def frontIn : TVec n m →ₗ[ℂ] Tang n m :=
  LinearMap.inl ℂ (TVec n m) (Conj (TVec n m))

def barProj : Tang n m →ₗ[ℂ] Base01 n :=
  (LinearMap.snd ℂ (BVec n) (Conj (BVec n))).comp (projection (pr n m))

def vertical (n m : ℕ) : Submodule ℂ (Tang n m) :=
  LinearMap.ker ((front (n := n) (m := m)).prod barProj)

def plane (d : QOp n m) : Submodule ℂ (Tang n m) :=
  LinearMap.ker (front - front.comp ((standardLift d).comp barProj))

abbrev NormalFiber (d : QOp n m) := Tang n m ⧸ plane d

def qD (d : QOp n m) : Tang n m →ₗ[ℂ] NormalFiber d := (plane d).mkQ

lemma mem_vertical (z : Tang n m) :
    z ∈ vertical n m ↔ z.1 = 0 ∧ barProj z = 0 := by
  change (z.1, barProj z) = ((0 : TVec n m), (0 : Base01 n)) ↔ _
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

lemma mem_plane (d : QOp n m) (z : Tang n m) :
    z ∈ plane d ↔ z.1 = (standardLift d (barProj z)).1 := by
  change z.1 - (standardLift d (barProj z)).1 = 0 ↔ _
  exact sub_eq_zero

lemma representative_data {d : QOp n m} {k : Lift n m} (hk : Represents d k)
    (b : Base01 n) : k b ∈ Ebar d ∧ barProj (k b) = b ∧ k b ∈ plane d := by
  have h := (right_iff d k).mpr hk b
  have hb : barProj (k b) = b := h.2
  refine ⟨h.1, hb, ?_⟩
  rw [mem_plane, hb]
  exact (common_components hk (standard_represents d) b).1

lemma standard_base (d : QOp n m) (b : Base01 n) :
    barProj (standardLift d b) = b :=
  (representative_data (standard_represents d) b).2.1

lemma standard_plane (d : QOp n m) (b : Base01 n) :
    standardLift d b ∈ plane d :=
  (representative_data (standard_represents d) b).2.2

lemma vertical_plane (d : QOp n m) {z : Tang n m} (hz : z ∈ vertical n m) :
    z ∈ plane d := by
  obtain ⟨h₁,h₂⟩ := (mem_vertical z).mp hz
  rw [mem_plane, h₁, h₂, map_zero] <;> rfl

lemma difference_in_vertical {d : QOp n m} {z w : Tang n m}
    (hz : z ∈ plane d) (hw : w ∈ plane d) (hb : barProj z = barProj w) :
    z - w ∈ vertical n m := by
  rw [mem_vertical]
  constructor
  · change z.1 - w.1 = 0
    rw [(mem_plane d z).mp hz, (mem_plane d w).mp hw, hb, sub_self]
  · rw [map_sub, hb, sub_self]

/-- The graph description is independent of the chosen representative. -/
lemma plane_iff_representative {d : QOp n m} {k : Lift n m} (hk : Represents d k)
    (z : Tang n m) : z ∈ plane d ↔ z - k (barProj z) ∈ vertical n m := by
  have h := representative_data hk (barProj z)
  constructor
  · intro hz
    exact difference_in_vertical hz h.2.2 h.2.1.symm
  · intro hz
    have hsum := (plane d).add_mem (vertical_plane d hz) h.2.2
    rwa [sub_add_cancel] at hsum

lemma quotient_zero {d : QOp n m} {z : Tang n m} (hz : z ∈ plane d) :
    qD d z = 0 := by
  change z ∈ LinearMap.ker (plane d).mkQ
  rwa [Submodule.ker_mkQ]

/-- The coefficient is real-linear on underlying base coordinates and
complex-linear on their conjugate space. -/
def coefficient (d : QOp n m) : BVec n →L[ℝ] TVec n m :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun b => (standardLift d (toConj b)).1
       map_add' := by
         intro b c
         change (standardLift d (toConj b + toConj c)).1 =
           (standardLift d (toConj b)).1 + (standardLift d (toConj c)).1
         rw [map_add] <;> rfl
       map_smul' := by
         intro r b
         change (standardLift d (toConj (r • b))).1 =
           r • (standardLift d (toConj b)).1
         rw [conj_real, map_smul]
         exact real_weight r _ } : BVec n →ₗ[ℝ] TVec n m)

abbrev CoeffSmooth (d : TVec n m → QOp n m) (p : TVec n m) :=
  ContDiffAt ℝ ∞ (fun t => coefficient (d t)) p

end NzLean.ComplexGeometry.MixedBracketTensor
end
