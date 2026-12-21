import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultOperator
import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.MixedBracket
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.RealFiberDolbeault

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Topology
open Complex (I I_mul_I)
open scoped ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NzLean.ComplexGeometry.Lemma215

/-
Source arXiv:2602.13838v3, §2, Curvature classes, Lemma 2.15,
lem:curv_def_rel_hol, RelHolConn_eq and Curvature11Local_eq.

The base and vertical frames represent the pullback tangent bundle and
relative tangent bundle. The splitting and quotient operator transform
by the actual real derivatives of adapted chart changes. Differentiating
the projection law proves descent of the projected bracket, since the
symmetric second derivative of the chart change cancels. This gives the
intrinsic bracket test and invariance of relative holomorphicity.

The parent result here is Lemma 2.15. Constructing the moduli spaces and
the nonabelian Hodge comparison for arbitrary curve families in Theorems
1.16 and 6.32 remains a separate problem.
-/

section RealCalculus

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

/-- A pair of real vectors represents the complex vector P₁ + i P₂. -/
def actC (A : E →L[ℝ] V) (P : E × E) : V := A P.1 + I • A P.2

def pushVec (L : E →L[ℝ] E) (P : E × E) : E × E := (L P.1, L P.2)

private theorem push_add (L : E →L[ℝ] E) (P Q : E × E) :
    pushVec L (P + Q) = pushVec L P + pushVec L Q := by
  change (L (P.1 + Q.1), L (P.2 + Q.2)) = (L P.1 + L Q.1, L P.2 + L Q.2)
  rw [map_add, map_add]

private theorem act_add (A : E →L[ℝ] V) (P Q : E × E) :
    actC A (P + Q) = actC A P + actC A Q := by
  change A (P.1 + Q.1) + I • A (P.2 + Q.2) =
    A P.1 + I • A P.2 + (A Q.1 + I • A Q.2)
  rw [map_add, map_add, smul_add]
  abel

/-- Complex bilinear extension of the real vector-field Lie bracket. -/
def bracketC (X Y : E → E × E) (p : E) : E × E :=
  (VectorField.lieBracket ℝ (fun z => (X z).1) (fun z => (Y z).1) p -
    VectorField.lieBracket ℝ (fun z => (X z).2) (fun z => (Y z).2) p,
   VectorField.lieBracket ℝ (fun z => (X z).1) (fun z => (Y z).2) p +
    VectorField.lieBracket ℝ (fun z => (X z).2) (fun z => (Y z).1) p)

private theorem clm_rule {A : E → F →L[ℝ] V} {g : E → F} {p : E}
    (ha : DifferentiableAt ℝ A p) (hg : DifferentiableAt ℝ g p) (a : E) :
    fderiv ℝ (fun z => A z (g z)) p a =
      fderiv ℝ A p a (g p) + A p (fderiv ℝ g p a) := by
  rw [(ha.hasFDerivAt.clm_apply hg.hasFDerivAt).fderiv] <;>
    first | rfl | exact add_comm _ _

private theorem clm_fixed {A : E → F →L[ℝ] V} {p : E}
    (ha : DifferentiableAt ℝ A p) (v : F) (a : E) :
    fderiv ℝ (fun z => A z v) p a = fderiv ℝ A p a v := by
  have hc := hasFDerivAt_const (𝕜 := ℝ) v p
  rw [clm_rule ha hc.differentiableAt, hc.fderiv]
  change fderiv ℝ A p a v + A p 0 = _
  rw [map_zero, add_zero]

private theorem fst_deriv {Z : E → F × F} {p : E}
    (h : DifferentiableAt ℝ Z p) (a : E) :
    fderiv ℝ (fun z => (Z z).1) p a = (fderiv ℝ Z p a).1 := by
  have e := congrArg (fun L : E →L[ℝ] F => L a) h.hasFDerivAt.fst.fderiv
  exact e

private theorem snd_deriv {Z : E → F × F} {p : E}
    (h : DifferentiableAt ℝ Z p) (a : E) :
    fderiv ℝ (fun z => (Z z).2) p a = (fderiv ℝ Z p a).2 := by
  have e := congrArg (fun L : E →L[ℝ] F => L a) h.hasFDerivAt.snd.fderiv
  exact e

private theorem act_rule {A : E → F →L[ℝ] V} {Z : E → F × F} {p : E}
    (ha : DifferentiableAt ℝ A p) (hz : DifferentiableAt ℝ Z p) (a : E) :
    fderiv ℝ (fun z => actC (A z) (Z z)) p a =
      actC (fderiv ℝ A p a) (Z p) + actC (A p) (fderiv ℝ Z p a) := by
  have hz₁ : DifferentiableAt ℝ (fun z => (Z z).1) p := hz.fst
  have hz₂ : DifferentiableAt ℝ (fun z => (Z z).2) p := hz.snd
  have h₁ : DifferentiableAt ℝ (fun z => A z (Z z).1) p := ha.clm_apply hz₁
  have h₂ : DifferentiableAt ℝ (fun z => A z (Z z).2) p := ha.clm_apply hz₂
  have h : HasFDerivAt (fun z => actC (A z) (Z z))
      (fderiv ℝ (fun z => A z (Z z).1) p +
        I • fderiv ℝ (fun z => A z (Z z).2) p) p :=
    h₁.hasFDerivAt.add (h₂.hasFDerivAt.const_smul I)
  rw [h.fderiv]
  change fderiv ℝ (fun z => A z (Z z).1) p a +
    I • fderiv ℝ (fun z => A z (Z z).2) p a = _
  rw [clm_rule ha hz₁, clm_rule ha hz₂, fst_deriv hz, snd_deriv hz, smul_add]
  unfold actC
  abel

private theorem act_fixed {A : E → F →L[ℝ] V} {p : E}
    (ha : DifferentiableAt ℝ A p) (P : F × F) (a : E) :
    fderiv ℝ (fun z => actC (A z) P) p a = actC (fderiv ℝ A p a) P := by
  have hc := hasFDerivAt_const (𝕜 := ℝ) P p
  have h := act_rule ha hc.differentiableAt a
  rw [hc.fderiv] at h
  simpa [actC] using h

private theorem act_diff {A : E → F →L[ℝ] V} {p : E}
    (ha : DifferentiableAt ℝ A p) (P : F × F) :
    DifferentiableAt ℝ (fun z => actC (A z) P) p := by
  have h₁ := ha.clm_apply (hasFDerivAt_const (𝕜 := ℝ) P.1 p).differentiableAt
  have h₂ := ha.clm_apply (hasFDerivAt_const (𝕜 := ℝ) P.2 p).differentiableAt
  exact (h₁.hasFDerivAt.add (h₂.hasFDerivAt.const_smul I)).differentiableAt

/-- Evaluation of the derivative of the vertical projection on two
complexified directions, with the first direction differentiating. -/
def quad (A : E → E →L[ℝ] V) (p : E) (P Q : E × E) : V :=
  actC (fderiv ℝ A p P.1) Q + I • actC (fderiv ℝ A p P.2) Q

/-- Minus the exterior derivative of the projection form. Its restriction
to the kernel computes the projected bracket. -/
def omegaC (A : E → E →L[ℝ] V) (p : E) (P Q : E × E) : V :=
  quad A p Q P - quad A p P Q

private theorem omega_swap (A : E → E →L[ℝ] V) (p : E) (P Q : E × E) :
    omegaC A p P Q = -omegaC A p Q P := by
  unfold omegaC
  abel

private theorem kernel_deriv {A : E → E →L[ℝ] V} {X : E → E × E} {p : E}
    (ha : DifferentiableAt ℝ A p) (hx : DifferentiableAt ℝ X p)
    (hk : (fun z => actC (A z) (X z)) =ᶠ[𝓝 p] (fun _ => (0 : V))) (a : E) :
    actC (fderiv ℝ A p a) (X p) = -actC (A p) (fderiv ℝ X p a) := by
  have h := act_rule ha hx a
  rw [hk.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : V) p).fderiv] at h
  exact eq_neg_iff_add_eq_zero.mpr h.symm

/-- Tensoriality of the projected bracket on the kernel, allowing
arbitrary differentiable vector fields in the two slots. -/
theorem projected_bracket {A : E → E →L[ℝ] V} {X Y : E → E × E} {p : E}
    (ha : DifferentiableAt ℝ A p) (hx : DifferentiableAt ℝ X p)
    (hy : DifferentiableAt ℝ Y p)
    (hX : (fun z => actC (A z) (X z)) =ᶠ[𝓝 p] (fun _ => (0 : V)))
    (hY : (fun z => actC (A z) (Y z)) =ᶠ[𝓝 p] (fun _ => (0 : V))) :
    actC (A p) (bracketC X Y p) = omegaC A p (X p) (Y p) := by
  unfold omegaC quad
  rw [kernel_deriv ha hx hX, kernel_deriv ha hx hX,
    kernel_deriv ha hy hY, kernel_deriv ha hy hY]
  unfold bracketC VectorField.lieBracket
  simp only [fst_deriv hx, fst_deriv hy, snd_deriv hx, snd_deriv hy,
    actC, map_sub, map_add, smul_sub, smul_add,
    smul_neg, smul_smul, I_mul_I, neg_one_smul]
  abel

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private theorem push_deriv {φ : E → E} {p : E}
    (hd : DifferentiableAt ℝ (fderiv ℝ φ) p) (P : E × E) (a : E) :
    fderiv ℝ (fun z => pushVec (fderiv ℝ φ z) P) p a =
      pushVec (fderiv ℝ (fderiv ℝ φ) p a) P := by
  have h₁ := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) P.1 p).differentiableAt
  have h₂ := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) P.2 p).differentiableAt
  unfold pushVec
  rw [(h₁.hasFDerivAt.prodMk h₂.hasFDerivAt).fderiv]
  change (fderiv ℝ (fun z => fderiv ℝ φ z P.1) p a,
    fderiv ℝ (fun z => fderiv ℝ φ z P.2) p a) = _
  rw [clm_fixed hd, clm_fixed hd]

/-- Naturality on the kernel follows from the first-order gluing law.
The derivative of the vertical frame change multiplies a zero vector.
The other correction is the Hessian of the coordinate change. -/
theorem omega_transport {A A' : E → E →L[ℝ] V} {φ : E → E}
    {J : E → V →L[ℝ] V} {p : E}
    (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ A' (φ p))
    (hf : ContDiffAt ℝ ∞ φ p) (hj : DifferentiableAt ℝ J p)
    (hi : ∀ v, J p (I • v) = I • J p v)
    (law : ∀ᶠ z in 𝓝 p, ∀ P : E × E,
      actC (A' (φ z)) (pushVec (fderiv ℝ φ z) P) = J z (actC (A z) P))
    {P Q : E × E} (hp : actC (A p) P = 0) (hq : actC (A p) Q = 0) :
    omegaC A' (φ p) (pushVec (fderiv ℝ φ p) P) (pushVec (fderiv ℝ φ p) Q) =
      J p (omegaC A p P Q) := by
  have hf₀ := hf.differentiableAt (by simp)
  have hf₁ : ContDiffAt ℝ ∞ (fderiv ℝ φ) p := hf.fderiv_right (by simp)
  have hd := hf₁.differentiableAt (by simp)
  have step (R : E × E) (hr : actC (A p) R = 0) (a : E) :
      actC (fderiv ℝ A' (φ p) (fderiv ℝ φ p a)) (pushVec (fderiv ℝ φ p) R) =
        J p (actC (fderiv ℝ A p a) R) -
          actC (A' (φ p)) (pushVec (fderiv ℝ (fderiv ℝ φ) p a) R) := by
    have hz : DifferentiableAt ℝ (fun z => pushVec (fderiv ℝ φ z) R) p :=
      (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) R.1 p).differentiableAt).prodMk
        (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) R.2 p).differentiableAt)
    have he : (fun z => actC ((A' ∘ φ) z) (pushVec (fderiv ℝ φ z) R)) =ᶠ[𝓝 p]
        (fun z => J z (actC (A z) R)) := law.mono (fun z hz' => hz' R)
    have hcomp : DifferentiableAt ℝ (A' ∘ φ) p := hb.comp p hf₀
    have h := act_rule hcomp hz a
    rw [he.fderiv_eq, clm_rule hj (act_diff ha R), hr, map_zero, zero_add,
      act_fixed ha, fderiv_comp p hb hf₀, ContinuousLinearMap.comp_apply,
      push_deriv hd] at h
    exact eq_sub_iff_add_eq.mpr h.symm
  have symm (a b : E) : fderiv ℝ (fderiv ℝ φ) p a b =
      fderiv ℝ (fderiv ℝ φ) p b a := hf.isSymmSndFDerivAt (by simp) a b
  have e₁ (R : E × E) : (pushVec (fderiv ℝ φ p) R).1 = fderiv ℝ φ p R.1 := rfl
  have e₂ (R : E × E) : (pushVec (fderiv ℝ φ p) R).2 = fderiv ℝ φ p R.2 := rfl
  simp only [omegaC, quad, e₁, e₂]
  rw [step P hp Q.1, step P hp Q.2, step Q hq P.1, step Q hq P.2]
  simp only [actC, pushVec, map_add, map_sub, hi, smul_add, smul_sub]
  rw [symm Q.1 P.1, symm Q.1 P.2, symm Q.2 P.1, symm Q.2 P.2]
  abel

end RealCalculus

section Complexification

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- Convert PaperGeometry's holomorphic and conjugate summands into the
real and imaginary parts of a complexified tangent vector. -/
def parts (s : SplitComplexification E) : E × E :=
  ((2 : ℂ)⁻¹ • (s.1 + ofConj s.2), (2 : ℂ)⁻¹ • (I • (ofConj s.2 - s.1)))

def plusDir (P : E × E) := P.1 + I • P.2

def minusDir (P : E × E) := P.1 - I • P.2

private theorem half_double (v : E) : (2 : ℂ)⁻¹ • (v + v) = v := by
  rw [← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private theorem plus_parts (s : SplitComplexification E) : plusDir (parts s) = s.1 := by
  change (2 : ℂ)⁻¹ • (s.1 + ofConj s.2) +
    I • ((2 : ℂ)⁻¹ • (I • (ofConj s.2 - s.1))) = s.1
  rw [smul_comm I (2 : ℂ)⁻¹, smul_smul I I, I_mul_I, neg_one_smul, ← smul_add]
  rw [show s.1 + ofConj s.2 + -(ofConj s.2 - s.1) = s.1 + s.1 by abel, half_double]

private theorem minus_parts (s : SplitComplexification E) :
    minusDir (parts s) = ofConj s.2 := by
  change (2 : ℂ)⁻¹ • (s.1 + ofConj s.2) -
    I • ((2 : ℂ)⁻¹ • (I • (ofConj s.2 - s.1))) = ofConj s.2
  rw [smul_comm I (2 : ℂ)⁻¹, smul_smul I I, I_mul_I, neg_one_smul, ← smul_sub]
  rw [show s.1 + ofConj s.2 - -(ofConj s.2 - s.1) =
    ofConj s.2 + ofConj s.2 by abel, half_double]

private theorem parts_onto (P : E × E) : ∃ s : SplitComplexification E, parts s = P := by
  refine ⟨(plusDir P, toConj (minusDir P)), ?_⟩
  apply Prod.ext
  · change (2 : ℂ)⁻¹ • (P.1 + I • P.2 + (P.1 - I • P.2)) = P.1
    rw [show P.1 + I • P.2 + (P.1 - I • P.2) = P.1 + P.1 by abel, half_double]
  · change (2 : ℂ)⁻¹ • (I • (P.1 - I • P.2 - (P.1 + I • P.2))) = P.2
    have h : I • (P.1 - I • P.2 - (P.1 + I • P.2)) = P.2 + P.2 := by
      simp only [smul_sub, smul_add, smul_smul, I_mul_I, neg_one_smul]
      abel
    rw [h, half_double]

private theorem parts_add (s t : SplitComplexification E) :
    parts (s + t) = parts s + parts t := by
  apply Prod.ext
  · change (2 : ℂ)⁻¹ • (s.1 + t.1 + (ofConj s.2 + ofConj t.2)) =
      (2 : ℂ)⁻¹ • (s.1 + ofConj s.2) + (2 : ℂ)⁻¹ • (t.1 + ofConj t.2)
    simp only [smul_add]
    abel
  · change (2 : ℂ)⁻¹ • (I • (ofConj s.2 + ofConj t.2 - (s.1 + t.1))) =
      (2 : ℂ)⁻¹ • (I • (ofConj s.2 - s.1)) + (2 : ℂ)⁻¹ • (I • (ofConj t.2 - t.1))
    simp only [smul_add, smul_sub]
    abel

private theorem split_diag (s : SplitComplexification E) :
    ((parts s).1, toConj (parts s).1) + I • ((parts s).2, toConj (parts s).2) = s := by
  apply Prod.ext
  · exact plus_parts s
  · have h := congrArg (fun z : E => toConj z) (minus_parts s)
    change toConj (parts s).1 - toConj (I • (parts s).2) = s.2 at h
    rw [toConj_smul] at h
    change toConj (parts s).1 - (starRingEnd ℂ I) • toConj (parts s).2 = s.2 at h
    rw [Complex.conj_I, neg_smul, sub_neg_eq_add] at h
    exact h

private theorem act_expand (L : E →L[ℝ] V) (P : E × E) :
    actC L P = (L - antiPart L) (plusDir P) + antiPart L (minusDir P) := by
  have h : antiPart L (I • P.2) + antiPart L (I • P.2) =
      L (I • P.2) - I • L P.2 := by
    rw [antiPart_apply, smul_smul I I, I_mul_I, neg_one_smul, map_neg, smul_neg,
      ← two_smul ℂ, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    abel
  simp only [actC, plusDir, minusDir, sub_apply, map_add, map_sub]
  calc
    _ = L P.1 + L (I • P.2) -
        (antiPart L (I • P.2) + antiPart L (I • P.2)) := by rw [h]; abel
    _ = _ := by abel

private theorem act_parts (L : E →L[ℝ] V) (s : SplitComplexification E) :
    actC L (parts s) = (L - antiPart L) s.1 + antiPart L (ofConj s.2) := by
  rw [act_expand, plus_parts, minus_parts]

private theorem hol_smul (L : E →L[ℝ] V) (c : ℂ) (v : E) :
    (L - antiPart L) (c • v) = c • (L - antiPart L) v := by
  have hi (w : E) : (L - antiPart L) (I • w) = I • (L - antiPart L) w := by
    have h := act_expand L (0, w)
    change L 0 + I • L w = (L - antiPart L) (0 + I • w) + antiPart L (0 - I • w) at h
    rw [map_zero, zero_add, zero_add, zero_sub, map_neg, antiPart_apply_I, neg_neg] at h
    change (L - antiPart L) (I • w) = I • (L w - antiPart L w)
    rw [smul_sub, h]
    abel
  have hr (r : ℝ) (w : E) :
      (L - antiPart L) ((r : ℂ) • w) = (r : ℂ) • (L - antiPart L) w := by
    calc
      _ = (L - antiPart L) (r • w) := congrArg (L - antiPart L)
        (RCLike.real_smul_eq_coe_smul (K := ℂ) r w).symm
      _ = r • (L - antiPart L) w := (L - antiPart L).map_smul r w
      _ = _ := RCLike.real_smul_eq_coe_smul (K := ℂ) r ((L - antiPart L) w)
  calc
    _ = (L - antiPart L) (((c.re : ℂ) + (c.im : ℂ) * I) • v) := by rw [Complex.re_add_im]
    _ = ((c.re : ℂ) + (c.im : ℂ) * I) • (L - antiPart L) v := by
      simp only [add_smul, mul_smul, map_add, hr, hi]
    _ = _ := by rw [Complex.re_add_im]

/-- Complexification of a real differential with complex target. -/
def extendOne (L : E →L[ℝ] V) : SplitComplexification E →ₗ[ℂ] V where
  toFun s := actC L (parts s)
  map_add' s t := by rw [parts_add, act_add]
  map_smul' c s := by
    change actC L (parts (c • s)) = c • actC L (parts s)
    rw [act_parts, act_parts]
    change (L - antiPart L) (c • s.1) + antiPart L (ofConj (c • s.2)) = _
    simp only [hol_smul, ofConj_smul, antiPart_smul, starRingEnd_apply, star_star, smul_add]

def extendMap : (E →L[ℝ] V) →ₗ[ℂ] (SplitComplexification E →ₗ[ℂ] V) where
  toFun := extendOne
  map_add' A B := by
    apply LinearMap.ext
    intro s
    change A (parts s).1 + B (parts s).1 + I • (A (parts s).2 + B (parts s).2) =
      A (parts s).1 + I • A (parts s).2 + (B (parts s).1 + I • B (parts s).2)
    rw [smul_add]
    abel
  map_smul' c A := by
    apply LinearMap.ext
    intro s
    change c • A (parts s).1 + I • (c • A (parts s).2) =
      c • (A (parts s).1 + I • A (parts s).2)
    rw [smul_add, smul_comm I c]

def familyDeriv {G : Type*} [AddCommGroup G] [Module ℂ G]
    (a : E → G →ₗ[ℂ] V) (p : E)
    (h : ∀ u, DifferentiableAt ℝ (fun z => a z u) p) : G →ₗ[ℂ] (E →L[ℝ] V) where
  toFun u := fderiv ℝ (fun z => a z u) p
  map_add' u v := by
    have e : (fun z => a z (u + v)) = (fun z => a z u + a z v) :=
      funext (fun z => map_add (a z) u v)
    rw [e]
    exact ((h u).hasFDerivAt.add (h v).hasFDerivAt).fderiv
  map_smul' c u := by
    have e : (fun z => a z (c • u)) = (fun z => c • a z u) :=
      funext (fun z => map_smul (a z) c u)
    rw [e]
    exact ((h u).hasFDerivAt.const_smul c).fderiv

def SmoothSplitAt (g : E → SplitComplexification E) (p : E) : Prop :=
  ContDiffAt ℝ ∞ (fun z => (g z).1) p ∧ ContDiffAt ℝ ∞ (fun z => ofConj (g z).2) p

private theorem parts_smooth {g : E → SplitComplexification E} {p : E}
    (h : SmoothSplitAt g p) : ContDiffAt ℝ ∞ (fun z => parts (g z)) p := by
  have hc : ContDiffAt ℝ ∞ (fun _ : E => (2 : ℂ)⁻¹) p := contDiffAt_const
  have hi : ContDiffAt ℝ ∞ (fun _ : E => I) p := contDiffAt_const
  exact (hc.smul (h.1.add h.2)).prodMk (hc.smul (hi.smul (h.2.sub h.1)))

private theorem act_smooth {A : E → E →L[ℝ] V} {g : E → E × E} {p : E}
    (ha : ContDiffAt ℝ ∞ A p) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun z => actC (A z) (g z)) p := by
  have hi : ContDiffAt ℝ ∞ (fun _ : E => I) p := contDiffAt_const
  exact (ha.clm_apply hg.fst).add (hi.smul (ha.clm_apply hg.snd))

end Complexification

variable (B V : Type*)
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

abbrev Coord10 := B × V → B →ₗ[ℂ] SplitComplexification (B × V)

abbrev Coord01 := B × V → Conj B →ₗ[ℂ] SplitComplexification (B × V)

abbrev CoordDbar := B × V → DolbeaultOperator (LinearMap.fst ℂ B V)

variable {B V}

/-- The two coefficients with holomorphic vertical output. -/
def gamma (n : Coord10 B V) (p : B × V) : B →ₗ[ℂ] V :=
  (LinearMap.snd ℂ B V).comp ((LinearMap.fst ℂ (B × V) (Conj (B × V))).comp (n p))

def delta (d : CoordDbar B V) (p : B × V) : Conj B →ₗ[ℂ] V :=
  (LinearMap.snd ℂ B V).comp ((LinearMap.fst ℂ (B × V) (Conj B)).comp (d p).val)

def antiGamma (n : Coord10 B V) (p : B × V) (u : B) : V :=
  (ofConj (n p u).2).2

def gfun (n : Coord10 B V) (u : B) (p : B × V) := gamma n p u

def dfun (d : CoordDbar B V) (b : Conj B) (p : B × V) := delta d p b

/-- The projection in Curvature11Def_eq as a complex-linear map. -/
def projectionAt (n : Coord10 B V) (d : CoordDbar B V) (p : B × V) :
    SplitComplexification (B × V) →ₗ[ℂ] V :=
  let x := LinearMap.fst ℂ (B × V) (Conj (B × V))
  let y := LinearMap.snd ℂ (B × V) (Conj (B × V))
  let pr := LinearMap.fst ℂ B V
  (LinearMap.snd ℂ B V).comp x - (gamma n p).comp (pr.comp x) -
    (delta d p).comp ((conjMap pr).comp y)

/-- Smooth local coordinates of the two splittings. The real form is the
continuous-linear-map representation of the restriction of projectionAt
to the real diagonal. Its values are prescribed on the entire chart. -/
structure Piece (U : Set (B × V)) where
  n : Coord10 B V
  d : CoordDbar B V
  right : ∀ p ∈ U, ∀ u, ComplexConnections.projection (LinearMap.fst ℂ B V) (n p u) = (u, 0)
  smoothN : ∀ p ∈ U, ∀ u, SmoothSplitAt (fun z => n z u) p
  smoothD : ∀ p ∈ U, ∀ b, ContDiffAt ℝ ∞ (fun z => ((d z).val b).1) p
  form : B × V → (B × V) →L[ℝ] V
  realForm : ∀ p ∈ U, ∀ a, form p a = projectionAt n d p (a, toConj a)
  smoothForm : ∀ p ∈ U, ContDiffAt ℝ ∞ form p

/-- All smooth linear lifts of the given quotient operator. -/
def Lifts (U : Set (B × V)) (d : CoordDbar B V) (l : Coord01 B V) : Prop :=
  (∀ p ∈ U, ∀ b, quotientProjection (LinearMap.fst ℂ B V) (l p b) = (d p).val b) ∧
  ∀ p ∈ U, ∀ b, SmoothSplitAt (fun z => l z b) p

def liftWith (d : CoordDbar B V) (q : B →ₗ[ℂ] V) : Coord01 B V :=
  fun p => ((LinearMap.fst ℂ (B × V) (Conj B)).comp (d p).val).prod
    (conjMap ((LinearMap.id : B →ₗ[ℂ] B).prod q))

/-- A representative of the quotient value, with arbitrary conjugate
vertical component. -/
def K (d : CoordDbar B V) (p : B × V) (b : Conj B) (w : V) :
    SplitComplexification (B × V) := (((d p).val b).1, toConj (ofConj b, w))

def vert (v w : V) : SplitComplexification (B × V) :=
  ((0, v), toConj ((0 : B), w))

def liftTail (l : Coord01 B V) (p : B × V) (b : Conj B) := (ofConj (l p b).2).2

section Local

variable {U : Set (B × V)} (A : Piece U) {p : B × V}

private theorem liftWith_lifts (q : B →ₗ[ℂ] V) : Lifts U A.d (liftWith A.d q) := by
  constructor
  · intro z _ b
    exact Prod.ext rfl ((A.d z).property.2 b).symm
  · intro z hz b
    refine ⟨A.smoothD z hz b, ?_⟩
    change ContDiffAt ℝ ∞ (fun _ : B × V => (ofConj b, q (ofConj b))) z
    exact contDiffAt_const

private theorem K_form (d : CoordDbar B V) (z : B × V) (b : Conj B) (w : V) :
    K d z b w = ((0, delta d z b), toConj (ofConj b, w)) := by
  exact Prod.ext (Prod.ext ((d z).property.1 b) rfl) rfl

private theorem H_form (hp : p ∈ U) (u : B) :
    A.n p u = ((u, gamma A.n p u), toConj ((0 : B), antiGamma A.n p u)) := by
  have e : (A.n p u).1.1 = u := congrArg Prod.fst (A.right p hp u)
  have h : (ofConj (A.n p u).2).1 = 0 :=
    congrArg (fun s : SplitComplexification B => ofConj s.2) (A.right p hp u)
  have he : ofConj (A.n p u).2 = (0, antiGamma A.n p u) := Prod.ext h rfl
  exact Prod.ext (Prod.ext e rfl) (congrArg (fun z : B × V => toConj z) he)

private theorem lift_rep {W : Set (B × V)} {d : CoordDbar B V} {l : Coord01 B V}
    (hl : Lifts W d l) (hp : p ∈ W) (b : Conj B) :
    l p b = K d p b (liftTail l p b) := by
  have firstEq := congrArg (fun t : QuotientModel (B × V) B => t.1) (hl.1 p hp b)
  have e := (congrArg Prod.snd (hl.1 p hp b)).trans ((d p).property.2 b)
  have h : (ofConj (l p b).2).1 = ofConj b := congrArg (fun t : Conj B => ofConj t) e
  have he : ofConj (l p b).2 = (ofConj b, liftTail l p b) := Prod.ext h rfl
  have secondEq := congrArg (fun z : B × V => toConj z) he
  exact Prod.ext firstEq secondEq

private theorem form_eval (hp : p ∈ U) (s : SplitComplexification (B × V)) :
    actC (A.form p) (parts s) =
      s.1.2 - gamma A.n p s.1.1 - delta A.d p (toConj (ofConj s.2).1) := by
  rw [actC, A.realForm p hp, A.realForm p hp, ← map_smul, ← map_add, split_diag] <;> rfl

/-- Subtracting the two horizontal components with any full lift gives
the same holomorphic vertical projection. -/
theorem projection_via_lift {W : Set (B × V)} {l : Coord01 B V}
    (hp : p ∈ U) (hw : p ∈ W) (hl : Lifts W A.d l)
    (s : SplitComplexification (B × V)) :
    actC (A.form p) (parts s) =
      (s - A.n p s.1.1 - l p (toConj (ofConj s.2).1)).1.2 := by
  rw [form_eval A hp, lift_rep hl hw] <;> rfl

private theorem act_H {r : B × V} (hr : r ∈ U) (hp : p ∈ U) (u : B) :
    actC (A.form r) (parts (A.n p u)) = gamma A.n p u - gamma A.n r u := by
  rw [form_eval A hr, H_form A hp]
  change gamma A.n p u - gamma A.n r u - delta A.d r 0 = _
  rw [map_zero, sub_zero]

private theorem act_K {r : B × V} (hr : r ∈ U) (z : B × V) (b : Conj B) (w : V) :
    actC (A.form r) (parts (K A.d z b w)) = delta A.d z b - delta A.d r b := by
  rw [form_eval A hr, K_form]
  change delta A.d z b - gamma A.n r 0 - delta A.d r b = _
  rw [map_zero, sub_zero]

private theorem act_vert (hp : p ∈ U) (v w : V) :
    actC (A.form p) (parts (vert (B := B) v w)) = v := by
  rw [form_eval A hp]
  change v - gamma A.n p 0 - delta A.d p 0 = v
  rw [map_zero, map_zero, sub_zero, sub_zero]

private theorem ker_H (hp : p ∈ U) (u : B) : actC (A.form p) (parts (A.n p u)) = 0 := by
  rw [act_H A hp hp, sub_self]

private theorem ker_K (hp : p ∈ U) (b : Conj B) (w : V) :
    actC (A.form p) (parts (K A.d p b w)) = 0 := by
  rw [act_K A hp, sub_self]

private theorem decomposition (hp : p ∈ U) (s : SplitComplexification (B × V)) :
    ∃ (u : B) (b : Conj B) (v w : V), s = A.n p u + K A.d p b 0 + vert v w := by
  let u := s.1.1
  let b := toConj (ofConj s.2).1
  refine ⟨u, b, s.1.2 - (gamma A.n p u + delta A.d p b),
    (ofConj s.2).2 - antiGamma A.n p u, ?_⟩
  rw [H_form A hp, K_form]
  apply Prod.ext
  · apply Prod.ext
    · change u = u + 0 + 0
      simp
    · change s.1.2 = gamma A.n p u + delta A.d p b +
        (s.1.2 - (gamma A.n p u + delta A.d p b))
      abel
  · have h : ofConj s.2 = ((0 : B), antiGamma A.n p u) + ((ofConj s.2).1, (0 : V)) +
        ((0 : B), (ofConj s.2).2 - antiGamma A.n p u) := by
      apply Prod.ext
      · change (ofConj s.2).1 = 0 + (ofConj s.2).1 + 0
        abel
      · change (ofConj s.2).2 = antiGamma A.n p u + 0 +
          ((ofConj s.2).2 - antiGamma A.n p u)
        abel
    exact congrArg (fun z : B × V => toConj z) h

private theorem differentiable_g (hp : p ∈ U) (u : B) :
    DifferentiableAt ℝ (gfun A.n u) p :=
  (A.smoothN p hp u).1.snd.differentiableAt (by simp)

private theorem differentiable_d (hp : p ∈ U) (b : Conj B) :
    DifferentiableAt ℝ (dfun A.d b) p :=
  (A.smoothD p hp b).snd.differentiableAt (by simp)

/-- The bilinear map on the two base summands evaluated using the
representative with zero conjugate vertical component. -/
def chartForm (hp : p ∈ U) : B →ₗ[ℂ] Conj B →ₗ[ℂ] V :=
  let G := (extendMap (E := B × V) (V := V)).comp
    (familyDeriv (gamma A.n) p (differentiable_g A hp))
  let D := (extendMap (E := B × V) (V := V)).comp
    (familyDeriv (delta A.d) p (differentiable_d A hp))
  D.flip.comp (A.n p) - (G.flip.comp ((liftWith A.d 0) p)).flip

private theorem chartForm_apply (hp : p ∈ U) (u : B) (b : Conj B) :
    chartForm A hp u b =
      extendMap (fderiv ℝ (dfun A.d b) p) (A.n p u) -
      extendMap (fderiv ℝ (gfun A.n u) p) (K A.d p b 0) := rfl

private theorem quad_negative {P : SplitComplexification (B × V)}
    {g : B × V → V} {c : V} (hp : p ∈ U) (hg : DifferentiableAt ℝ g p)
    (he : (fun z => actC (A.form z) (parts P)) =ᶠ[𝓝 p] (fun z => c - g z))
    (Q : SplitComplexification (B × V)) :
    quad A.form p (parts Q) (parts P) = -extendMap (fderiv ℝ g p) Q := by
  have h (a : B × V) : actC (fderiv ℝ A.form p a) (parts P) = -fderiv ℝ g p a := by
    have ht := act_fixed ((A.smoothForm p hp).differentiableAt (by simp)) (parts P) a
    have hc := hasFDerivAt_const (𝕜 := ℝ) c p
    rw [he.fderiv_eq, fderiv_fun_sub hc.differentiableAt hg, hc.fderiv] at ht
    change (0 : V) - fderiv ℝ g p a = _ at ht
    rw [zero_sub] at ht
    exact ht.symm
  unfold quad
  rw [h, h]
  change -fderiv ℝ g p (parts Q).1 + I • -fderiv ℝ g p (parts Q).2 =
    -(fderiv ℝ g p (parts Q).1 + I • fderiv ℝ g p (parts Q).2)
  rw [smul_neg]
  abel

private theorem mixed_raw (ho : IsOpen U) (hp : p ∈ U) (u : B) (b : Conj B) (w : V) :
    omegaC A.form p (parts (A.n p u)) (parts (K A.d p b w)) =
      extendMap (fderiv ℝ (dfun A.d b) p) (A.n p u) -
      extendMap (fderiv ℝ (gfun A.n u) p) (K A.d p b w) := by
  have hn : (fun z => actC (A.form z) (parts (A.n p u))) =ᶠ[𝓝 p]
      (fun z => gamma A.n p u - gfun A.n u z) := by
    filter_upwards [ho.mem_nhds hp] with z hz
    exact act_H A hz hp u
  have hd : (fun z => actC (A.form z) (parts (K A.d p b w))) =ᶠ[𝓝 p]
      (fun z => delta A.d p b - dfun A.d b z) := by
    filter_upwards [ho.mem_nhds hp] with z hz
    exact act_K A hz p b w
  unfold omegaC
  rw [quad_negative A hp (differentiable_g A hp u) hn,
    quad_negative A hp (differentiable_d A hp b) hd]
  abel

/-- The lift defect is minus the antiholomorphic vertical derivative
of the holomorphic vertical coefficient of the (1,0)-connection. -/
theorem mixed_defect (ho : IsOpen U) (hp : p ∈ U) (u : B) (b : Conj B) (w : V) :
    omegaC A.form p (parts (A.n p u)) (parts (K A.d p b w)) =
      chartForm A hp u b - dbar (gfun A.n u) p (0, w) := by
  have ek : K A.d p b w = K A.d p b 0 + vert (B := B) 0 w := by
    apply Prod.ext
    · change ((A.d p).val b).1 = ((A.d p).val b).1 + 0
      rw [add_zero]
    · have h : (ofConj b, w) = (ofConj b, (0 : V)) + ((0 : B), w) := by
        apply Prod.ext <;> simp
      exact congrArg (fun z : B × V => toConj z) h
  have hv : extendMap (fderiv ℝ (gfun A.n u) p) (vert (B := B) 0 w) =
      dbar (gfun A.n u) p (0, w) := by
    let L := fderiv ℝ (gfun A.n u) p
    change actC L (parts (vert (B := B) 0 w)) = antiPart L (0, w)
    rw [act_parts]
    change (L - antiPart L) 0 + antiPart L (0, w) = _
    rw [map_zero, zero_add]
  rw [mixed_raw A ho hp, ek, map_add, hv, chartForm_apply A hp]
  abel

/-- The projected vertical bracket in the order used in the paper. -/
theorem vertical_value (ho : IsOpen U) (hp : p ∈ U) (u : B) (w : V) :
    omegaC A.form p (parts (vert (B := B) 0 w)) (parts (A.n p u)) =
      dbar (gfun A.n u) p (0, w) := by
  have ek : K A.d p 0 w = vert (B := B) 0 w := by
    rw [K_form, map_zero] <;> rfl
  have h := mixed_defect A ho hp u 0 w
  rw [ek, map_zero, zero_sub] at h
  rw [omega_swap, h, neg_neg]

/-- Wirtinger derivative in the holomorphic directions. -/
def dz (g : B × V → V) (z : B × V) : (B × V) →L[ℝ] V :=
  fderiv ℝ g z - dbar g z

/-- Curvature11Local_eq on (u,b), with b in the conjugate base space.
Evaluating on coordinate frame vectors gives the coefficient of
 dsⁱ ∧ dbar sʲ. The last three directional evaluations perform the
three contractions over the vertical indices in their original order. -/
def localValue (n : Coord10 B V) (d : CoordDbar B V) (z : B × V) (u : B) (b : Conj B) : V :=
  dz (dfun d b) z (u, 0) - dbar (gfun n u) z (ofConj b, 0) +
    dz (dfun d b) z (0, gamma n z u) - dz (gfun n u) z (0, delta d z b) +
    dbar (dfun d b) z (0, antiGamma n z u)

theorem chart_formula (hp : p ∈ U) (u : B) (b : Conj B) :
    chartForm A hp u b = localValue A.n A.d p u b := by
  rw [chartForm_apply A hp]
  change actC (fderiv ℝ (dfun A.d b) p) (parts (A.n p u)) -
    actC (fderiv ℝ (gfun A.n u) p) (parts (K A.d p b 0)) = _
  rw [act_parts, act_parts, H_form A hp, K_form]
  change dz (dfun A.d b) p (u, gamma A.n p u) +
    dbar (dfun A.d b) p (0, antiGamma A.n p u) -
      (dz (gfun A.n u) p (0, delta A.d p b) + dbar (gfun A.n u) p (ofConj b, 0)) = _
  have e : (u, gamma A.n p u) = (u, (0 : V)) + ((0 : B), gamma A.n p u) := by
    apply Prod.ext <;> simp
  unfold localValue
  rw [e, map_add]
  abel

private def smoothValue (u : B) (b : Conj B) (z : B × V) : V :=
  actC (fderiv ℝ (dfun A.d b) z) (parts (A.n z u)) -
    actC (fderiv ℝ (gfun A.n u) z) (parts (liftWith A.d 0 z b))

private theorem smooth_value (hp : p ∈ U) (u : B) (b : Conj B) :
    ContDiffAt ℝ ∞ (smoothValue A u b) p := by
  have hg : ContDiffAt ℝ ∞ (gfun A.n u) p := (A.smoothN p hp u).1.snd
  have hd : ContDiffAt ℝ ∞ (dfun A.d b) p := (A.smoothD p hp b).snd
  have hg' : ContDiffAt ℝ ∞ (fderiv ℝ (gfun A.n u)) p := hg.fderiv_right (by simp)
  have hd' : ContDiffAt ℝ ∞ (fderiv ℝ (dfun A.d b)) p := hd.fderiv_right (by simp)
  exact (act_smooth hd' (parts_smooth (A.smoothN p hp u))).sub
    (act_smooth hg' (parts_smooth ((liftWith_lifts A 0).2 p hp b)))

/-- The composite of Curvature11Def_eq on coordinate vector fields. -/
def bracketValue (l : Coord01 B V) (z : B × V) (u : B) (b : Conj B) : V :=
  actC (A.form z) (bracketC (fun y => parts (A.n y u)) (fun y => parts (l y b)) z)

theorem bracket_value (ho : IsOpen U) {W : Set (B × V)} (hw : IsOpen W)
    (sub : W ⊆ U) {l : Coord01 B V} (hl : Lifts W A.d l) (hp : p ∈ W)
    (u : B) (b : Conj B) :
    bracketValue A l p u b = chartForm A (sub hp) u b -
      dbar (gfun A.n u) p (0, liftTail l p b) := by
  have hn : (fun z => actC (A.form z) (parts (A.n z u))) =ᶠ[𝓝 p]
      (fun _ => (0 : V)) := by
    filter_upwards [hw.mem_nhds hp] with z hz
    exact ker_H A (sub hz) u
  have hk : (fun z => actC (A.form z) (parts (l z b))) =ᶠ[𝓝 p]
      (fun _ => (0 : V)) := by
    filter_upwards [hw.mem_nhds hp] with z hz
    rw [lift_rep hl hz]
    exact ker_K A (sub hz) b _
  have ha := (A.smoothForm p (sub hp)).differentiableAt (by simp)
  have hx := (parts_smooth (A.smoothN p (sub hp) u)).differentiableAt (by simp)
  have hy := (parts_smooth (hl.2 p hp b)).differentiableAt (by simp)
  calc
    _ = omegaC A.form p (parts (A.n p u)) (parts (l p b)) :=
      projected_bracket ha hx hy hn hk
    _ = _ := by rw [lift_rep hl hp, mixed_defect A ho (sub hp)]

private theorem probe (ho : IsOpen U) (hp : p ∈ U) (q : B →ₗ[ℂ] V) (u : B) (b : Conj B) :
    bracketValue A (liftWith A.d q) p u b = chartForm A hp u b -
      dbar (gfun A.n u) p (0, q (ofConj b)) := by
  exact bracket_value A ho ho (fun _ h => h) (liftWith_lifts A q) hp u b

theorem zero_lift_formula (ho : IsOpen U) (hp : p ∈ U) (u : B) (b : Conj B) :
    bracketValue A (liftWith A.d 0) p u b = localValue A.n A.d p u b := by
  rw [probe A ho hp]
  change chartForm A hp u b - dbar (gfun A.n u) p 0 = _
  rw [map_zero, sub_zero, chart_formula A hp]

/-- RelHolConn_eq in directional form, equivalent to all its coordinate
components vanishing. -/
def RelativeAt (n : Coord10 B V) (z : B × V) : Prop :=
  ∀ (u : B) (w : V), dbar (gfun n u) z (0, w) = 0

private theorem existsTest (u : B) (hu : u ≠ 0) (w : V) :
    ∃ (q : B →ₗ[ℂ] V) (v : B), q v = w := by
  classical
  let e := Module.Free.chooseBasis ℂ B
  have hex : ∃ i, e.repr u i ≠ 0 := by
    by_contra h
    apply hu
    apply e.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    change e.repr u i = 0
    exact Classical.byContradiction (fun hi => h ⟨i, hi⟩)
  obtain ⟨i, _⟩ := hex
  refine ⟨(e.coord i).smulRight w, e i, ?_⟩
  change e.repr (e i) i • w = w
  rw [e.repr_self, Finsupp.single_eq_same, one_smul]

private theorem relative_of_probes (ho : IsOpen U) (hp : p ∈ U)
    (h : ∀ q : B →ₗ[ℂ] V, ∀ u b,
      bracketValue A (liftWith A.d 0) p u b = bracketValue A (liftWith A.d q) p u b) :
    RelativeAt A.n p := by
  intro u w
  by_cases hu : u = 0
  · subst u
    have e : gfun A.n 0 = fun _ => (0 : V) := funext (fun z => map_zero (gamma A.n z))
    rw [e]
    unfold dbar
    rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : V) p).fderiv, antiPart_apply]
    simp
  · obtain ⟨q, v, hq⟩ := existsTest u hu w
    have e := h q u (toConj v)
    rw [probe A ho hp, probe A ho hp] at e
    change chartForm A hp u (toConj v) - dbar (gfun A.n u) p 0 =
      chartForm A hp u (toConj v) - dbar (gfun A.n u) p (0, q v) at e
    rw [map_zero, sub_zero, hq] at e
    calc
      _ = chartForm A hp u (toConj v) -
          (chartForm A hp u (toConj v) - dbar (gfun A.n u) p (0, w)) := by abel
      _ = 0 := by rw [← e, sub_self]

/-- The intrinsic bracket condition before Lemma 2.15, tested on all
local sections of the two indicated distributions. -/
def VerticalTest : Prop :=
  ∀ p ∈ U, ∀ X Y : B × V → (B × V) × (B × V),
    DifferentiableAt ℝ X p → DifferentiableAt ℝ Y p →
    (∀ᶠ z in 𝓝 p, ∃ w : V, X z = parts (vert (B := B) 0 w)) →
    (∀ᶠ z in 𝓝 p, ∃ u : B, Y z = parts (A.n z u)) →
    actC (A.form p) (bracketC X Y p) = 0

private theorem vertical_bracket (ho : IsOpen U) (hp : p ∈ U)
    {X Y : B × V → (B × V) × (B × V)}
    (hx : DifferentiableAt ℝ X p) (hy : DifferentiableAt ℝ Y p)
    (hv : ∀ᶠ z in 𝓝 p, ∃ w : V, X z = parts (vert (B := B) 0 w))
    (hh : ∀ᶠ z in 𝓝 p, ∃ u : B, Y z = parts (A.n z u)) :
    actC (A.form p) (bracketC X Y p) = omegaC A.form p (X p) (Y p) := by
  apply projected_bracket ((A.smoothForm p hp).differentiableAt (by simp)) hx hy
  · filter_upwards [ho.mem_nhds hp, hv] with z hz h
    obtain ⟨w, hw⟩ := h
    rw [hw, act_vert A hz]
  · filter_upwards [ho.mem_nhds hp, hh] with z hz h
    obtain ⟨u, hu⟩ := h
    rw [hu, ker_H A hz]

theorem vertical_criterion (ho : IsOpen U) :
    VerticalTest A ↔ ∀ p ∈ U, RelativeAt A.n p := by
  constructor
  · intro h z hz u w
    let X : B × V → (B × V) × (B × V) := fun _ => parts (vert (B := B) 0 w)
    let Y : B × V → (B × V) × (B × V) := fun y => parts (A.n y u)
    have hx : DifferentiableAt ℝ X z :=
      (hasFDerivAt_const (𝕜 := ℝ) (parts (vert (B := B) 0 w)) z).differentiableAt
    have hy : DifferentiableAt ℝ Y z :=
      (parts_smooth (A.smoothN z hz u)).differentiableAt (by simp)
    have hv : ∀ᶠ y in 𝓝 z, ∃ v : V, X y = parts (vert (B := B) 0 v) :=
      Eventually.of_forall (fun _ => ⟨w, rfl⟩)
    have hh : ∀ᶠ y in 𝓝 z, ∃ a : B, Y y = parts (A.n y a) :=
      Eventually.of_forall (fun _ => ⟨u, rfl⟩)
    exact (vertical_value A ho hz u w).symm.trans
      ((vertical_bracket A ho hz hx hy hv hh).symm.trans (h z hz X Y hx hy hv hh))
  · intro h z hz X Y hx hy hv hh
    obtain ⟨w, hw⟩ := hv.self_of_nhds
    obtain ⟨u, hu⟩ := hh.self_of_nhds
    rw [vertical_bracket A ho hz hx hy hv hh, hw, hu, vertical_value A ho hz, h z hz]

end Local

section Atlas

universe a

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

def transition {M : Type*} [TopologicalSpace M] (c e : OpenPartialHomeomorph X M) : M → M :=
  fun z => e (c.symm z)

/-- Adapted coordinates for f. The base frame is the differential of
the base chart and the vertical frame is the differential restricted to
the fiber. The last two laws identify these derivatives on overlaps.
The vertical derivative is complex linear, while the total coordinate
change need only be real smooth. -/
structure BundleAtlas (ι : Type*) (f : X → S) (T : S → Type a) (W : X → Type a)
    [∀ s, AddCommGroup (T s)] [∀ s, Module ℂ (T s)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] where
  frames : RealBundleFrames (fun x => T (f x)) W (B × V) B V ι
  base : ι → OpenPartialHomeomorph S B
  baseCover : ∀ s, ∃ i, s ∈ (base i).source
  over : ∀ i x, x ∈ (frames.chart i).source →
    f x ∈ (base i).source ∧ (frames.chart i x).1 = base i (f x)
  baseHol : ∀ i j s, s ∈ (base i).source → s ∈ (base j).source →
    DifferentiableAt ℂ (transition (base i) (base j)) (base i s)
  smooth : ∀ i j x, x ∈ (frames.chart i).source → x ∈ (frames.chart j).source →
    ContDiffAt ℝ ∞ (transition (frames.chart i) (frames.chart j)) (frames.chart i x)
  horizontal : ∀ i j x (hi : x ∈ (frames.chart i).source) (hj : x ∈ (frames.chart j).source)
    (t : T (f x)), fderiv ℂ (transition (base i) (base j)) (base i (f x))
      (frames.horizontal i ⟨x, hi⟩ t) = frames.horizontal j ⟨x, hj⟩ t
  vertical : ∀ i j x (hi : x ∈ (frames.chart i).source) (hj : x ∈ (frames.chart j).source)
    (v : V), fderiv ℝ (transition (frames.chart i) (frames.chart j)) (frames.chart i x) (0, v) =
      (0, frames.vertical j ⟨x, hj⟩ ((frames.vertical i ⟨x, hi⟩).symm v))

variable {ι : Type*} {f : X → S} {T : S → Type a} {W : X → Type a}
  [∀ s, AddCommGroup (T s)] [∀ s, Module ℂ (T s)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]

namespace BundleAtlas

variable (C : BundleAtlas (B := B) (V := V) ι f T W)

abbrev chart (i : ι) := C.frames.chart i

abbrev baseFrame (i : ι) (x : X) (h : x ∈ (C.chart i).source) : T (f x) ≃ₗ[ℂ] B :=
  C.frames.horizontal i ⟨x, h⟩

abbrev vertFrame (i : ι) (x : X) (h : x ∈ (C.chart i).source) : W x ≃ₗ[ℂ] V :=
  C.frames.vertical i ⟨x, h⟩

def baseChange (i j : ι) (x : X) (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) :
    B ≃ₗ[ℂ] B := (C.baseFrame i x hi).symm.trans (C.baseFrame j x hj)

def vertChange (i j : ι) (x : X) (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) :
    V ≃ₗ[ℂ] V := (C.vertFrame i x hi).symm.trans (C.vertFrame j x hj)

def changeDeriv (i j : ι) (x : X) : (B × V) →L[ℝ] B × V :=
  fderiv ℝ (transition (C.chart i) (C.chart j)) (C.chart i x)

theorem baseChange_derivative (i j : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) (u : B) :
    fderiv ℂ (transition (C.base i) (C.base j)) (C.base i (f x)) u =
      C.baseChange i j x hi hj u := by
  have e := C.horizontal i j x hi hj ((C.baseFrame i x hi).symm u)
  change fderiv ℂ (transition (C.base i) (C.base j)) (C.base i (f x))
    (C.baseFrame i x hi ((C.baseFrame i x hi).symm u)) = _ at e
  rw [LinearEquiv.apply_symm_apply] at e
  exact e

theorem change_vertical (i j : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) (v : V) :
    C.changeDeriv i j x (0, v) = (0, C.vertChange i j x hi hj v) :=
  C.vertical i j x hi hj v

end BundleAtlas

variable {C : BundleAtlas (B := B) (V := V) ι f T W}

/-- A smooth (1,0)-connection and a quotient-valued Dolbeault operator
on the covered bundle. The first law gives descent of horizontal lifts.
The second gives descent modulo the conjugate vertical space. Both laws
concern the splittings themselves. -/
structure Operator (C : BundleAtlas (B := B) (V := V) ι f T W) where
  data : ∀ i, Piece (C.chart i).target
  agree10 : ∀ i j x (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) (u : B),
    pushVec (C.changeDeriv i j x) (parts ((data i).n (C.chart i x) u)) =
      parts ((data j).n (C.chart j x) (C.baseChange i j x hi hj u))
  agree01 : ∀ i j x (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) (b : Conj B),
    ∃ w : V, pushVec (C.changeDeriv i j x) (parts (K (data i).d (C.chart i x) b 0)) =
      parts (K (data j).d (C.chart j x) (toConj (C.baseChange i j x hi hj (ofConj b))) w)

private theorem parts_vert (v w : V) :
    parts (vert (B := B) v w) =
      (((0 : B), (2 : ℂ)⁻¹ • (v + w)), ((0 : B), (2 : ℂ)⁻¹ • (I • (w - v)))) := by
  apply Prod.ext
  · apply Prod.ext
    · change (2 : ℂ)⁻¹ • ((0 : B) + 0) = 0
      simp
    · rfl
  · apply Prod.ext
    · change (2 : ℂ)⁻¹ • (I • ((0 : B) - 0)) = 0
      simp
    · rfl

private theorem push_vert (C : BundleAtlas (B := B) (V := V) ι f T W)
    (i j : ι) (x : X) (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source)
    (v w : V) :
    pushVec (C.changeDeriv i j x) (parts (vert (B := B) v w)) =
      parts (vert (B := B) (C.vertChange i j x hi hj v) (C.vertChange i j x hi hj w)) := by
  rw [parts_vert, parts_vert]
  change (C.changeDeriv i j x (0, (2 : ℂ)⁻¹ • (v + w)),
    C.changeDeriv i j x (0, (2 : ℂ)⁻¹ • (I • (w - v)))) = _
  rw [C.change_vertical i j x hi hj, C.change_vertical i j x hi hj]
  simp only [map_smul, map_add, map_sub]

variable (D : Operator C)

/-- Descent of the projection follows by decomposing a tangent vector
into its two horizontal lifts and its two vertical components. -/
theorem projection_change (i j : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source)
    (P : (B × V) × (B × V)) :
    actC ((D.data j).form (C.chart j x)) (pushVec (C.changeDeriv i j x) P) =
      C.vertChange i j x hi hj (actC ((D.data i).form (C.chart i x)) P) := by
  have pi := (C.chart i).map_source hi
  have pj := (C.chart j).map_source hj
  obtain ⟨s, rfl⟩ := parts_onto P
  obtain ⟨u, b, v, w, rfl⟩ := decomposition (D.data i) pi s
  obtain ⟨t, ht⟩ := D.agree01 i j x hi hj b
  rw [parts_add, parts_add, push_add, push_add, D.agree10 i j x hi hj, ht,
    push_vert C i j x hi hj]
  simp only [act_add, ker_H (D.data i) pi, ker_H (D.data j) pj,
    ker_K (D.data i) pi, ker_K (D.data j) pj,
    act_vert (D.data i) pi, act_vert (D.data j) pj, zero_add]

def verticalJac (φ : B × V → B × V) (p : B × V) : V →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ B V).comp ((fderiv ℝ φ p).comp
    ((0 : V →L[ℝ] B).prod (ContinuousLinearMap.id ℝ V)))

private theorem verticalJac_diff {φ : B × V → B × V} {p : B × V}
    (hf : ContDiffAt ℝ ∞ φ p) : DifferentiableAt ℝ (verticalJac φ) p := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ φ) p := hf.fderiv_right (by simp)
  have h₁ := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.snd ℝ B V) p).differentiableAt
  have h₂ := (hasFDerivAt_const (𝕜 := ℝ)
    ((0 : V →L[ℝ] B).prod (ContinuousLinearMap.id ℝ V)) p).differentiableAt
  exact h₁.clm_comp ((h.differentiableAt (by simp)).clm_comp h₂)

private theorem jac_eq (C : BundleAtlas (B := B) (V := V) ι f T W)
    (i j : ι) (x : X) (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source)
    (v : V) : verticalJac (transition (C.chart i) (C.chart j)) (C.chart i x) v =
      C.vertChange i j x hi hj v :=
  congrArg Prod.snd (C.change_vertical i j x hi hj v)

private theorem projection_near (i j : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) :
    ∀ᶠ z in 𝓝 (C.chart i x), ∀ P : (B × V) × (B × V),
      actC ((D.data j).form (transition (C.chart i) (C.chart j) z))
        (pushVec (fderiv ℝ (transition (C.chart i) (C.chart j)) z) P) =
      verticalJac (transition (C.chart i) (C.chart j)) z (actC ((D.data i).form z) P) := by
  have ht := (C.chart i).map_source hi
  have hmem : (C.chart i).symm (C.chart i x) ∈ (C.chart j).source := by
    rwa [(C.chart i).left_inv hi]
  have hnear : ∀ᶠ z in 𝓝 (C.chart i x), (C.chart i).symm z ∈ (C.chart j).source :=
    ((C.chart i).symm.continuousAt ht).eventually ((C.chart j).open_source.mem_nhds hmem)
  filter_upwards [(C.chart i).open_target.mem_nhds ht, hnear] with z hz hz'
  intro P
  have e := projection_change D i j ((C.chart i).symm z) ((C.chart i).map_target hz) hz' P
  rw [← jac_eq C i j ((C.chart i).symm z) ((C.chart i).map_target hz) hz'] at e
  unfold BundleAtlas.changeDeriv at e
  rw [(C.chart i).right_inv hz] at e
  exact e

/-- The projected bracket on the kernel is an intrinsic vertical tensor. -/
theorem bracket_change (i j : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source)
    {P Q : (B × V) × (B × V)}
    (hp : actC ((D.data i).form (C.chart i x)) P = 0)
    (hq : actC ((D.data i).form (C.chart i x)) Q = 0) :
    omegaC (D.data j).form (C.chart j x)
      (pushVec (C.changeDeriv i j x) P) (pushVec (C.changeDeriv i j x) Q) =
      C.vertChange i j x hi hj (omegaC (D.data i).form (C.chart i x) P Q) := by
  let φ := transition (C.chart i) (C.chart j)
  have e : φ (C.chart i x) = C.chart j x := by
    change C.chart j ((C.chart i).symm (C.chart i x)) = _
    rw [(C.chart i).left_inv hi]
  have hf : ContDiffAt ℝ ∞ φ (C.chart i x) := C.smooth i j x hi hj
  have ha := ((D.data i).smoothForm _ ((C.chart i).map_source hi)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (D.data j).form (φ (C.chart i x)) := by
    rw [e]
    exact ((D.data j).smoothForm _ ((C.chart j).map_source hj)).differentiableAt (by simp)
  have hI (v : V) : verticalJac φ (C.chart i x) (I • v) = I • verticalJac φ (C.chart i x) v := by
    rw [jac_eq C i j x hi hj, jac_eq C i j x hi hj, map_smul]
  have h := omega_transport ha hb hf (verticalJac_diff hf) hI
    (projection_near D i j x hi hj) hp hq
  rw [e, jac_eq C i j x hi hj] at h
  exact h

/-- The transformation law of the vertical Dolbeault derivative follows
from the adapted transition and the projected vertical bracket. -/
theorem relative_derivative_change (i j : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) (u : B) (w : V) :
    C.vertChange i j x hi hj
      (dbar (gfun (D.data i).n u) (C.chart i x) (0, w)) =
    dbar (gfun (D.data j).n (C.baseChange i j x hi hj u)) (C.chart j x)
      (0, C.vertChange i j x hi hj w) := by
  have pi := (C.chart i).map_source hi
  have pj := (C.chart j).map_source hj
  have h := bracket_change D i j x hi hj (act_vert (D.data i) pi 0 w) (ker_H (D.data i) pi u)
  rw [push_vert C i j x hi hj, map_zero, D.agree10 i j x hi hj,
    vertical_value (D.data j) (C.chart j).open_target pj,
    vertical_value (D.data i) (C.chart i).open_target pi] at h
  exact h.symm

private theorem relative_move (i j : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source)
    (h : RelativeAt (D.data i).n (C.chart i x)) :
    RelativeAt (D.data j).n (C.chart j x) := by
  intro u w
  have e := relative_derivative_change D i j x hi hj
    ((C.baseChange i j x hi hj).symm u) ((C.vertChange i j x hi hj).symm w)
  rw [h, map_zero, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at e
  exact e.symm

theorem relative_change (i j : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) :
    RelativeAt (D.data i).n (C.chart i x) ↔ RelativeAt (D.data j).n (C.chart j x) :=
  ⟨relative_move D i j x hi hj, relative_move D j i x hj hi⟩

def RelativelyHolomorphic : Prop :=
  ∀ i, ∀ p ∈ (C.chart i).target, RelativeAt (D.data i).n p

/-- Independence under all smooth changes of the (0,1)-lift on every
open subchart, expressed directly as equality of projected brackets. -/
def LiftIndependent : Prop :=
  ∀ i, ∀ U : Set (B × V), IsOpen U → U ⊆ (C.chart i).target →
    ∀ l r : Coord01 B V, Lifts U (D.data i).d l → Lifts U (D.data i).d r →
    ∀ p ∈ U, ∀ (u : B) (b : Conj B),
      bracketValue (D.data i) l p u b = bracketValue (D.data i) r p u b

theorem lift_independent_iff_relative : LiftIndependent D ↔ RelativelyHolomorphic D := by
  constructor
  · intro h i p hp
    apply relative_of_probes (D.data i) (C.chart i).open_target hp
    intro q u b
    exact h i (C.chart i).target (C.chart i).open_target (fun _ hz => hz)
      (liftWith (D.data i).d 0) (liftWith (D.data i).d q)
      (liftWith_lifts (D.data i) 0) (liftWith_lifts (D.data i) q) p hp u b
  · intro h i U ho sub l r hl hr p hp u b
    have value (m : Coord01 B V) (hm : Lifts U (D.data i).d m) :
        bracketValue (D.data i) m p u b = chartForm (D.data i) (sub hp) u b := by
      rw [bracket_value (D.data i) (C.chart i).open_target ho sub hm hp,
        h i p (sub hp), sub_zero]
    exact (value l hl).trans (value r hr).symm

/-- When the vertical bracket defect vanishes, the local mixed forms
obey the tensor transition law. -/
theorem form_change (h : RelativelyHolomorphic D) (i j : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) (u : B) (b : Conj B) :
    C.vertChange i j x hi hj
      (chartForm (D.data i) ((C.chart i).map_source hi) u b) =
    chartForm (D.data j) ((C.chart j).map_source hj)
      (C.baseChange i j x hi hj u) (toConj (C.baseChange i j x hi hj (ofConj b))) := by
  have pi := (C.chart i).map_source hi
  have pj := (C.chart j).map_source hj
  obtain ⟨w, hw⟩ := D.agree01 i j x hi hj b
  have e := bracket_change D i j x hi hj (ker_H (D.data i) pi u) (ker_K (D.data i) pi b 0)
  rw [D.agree10 i j x hi hj, hw,
    mixed_defect (D.data j) (C.chart j).open_target pj,
    mixed_defect (D.data i) (C.chart i).open_target pi,
    h j _ pj, h i _ pi, sub_zero, sub_zero] at e
  exact e.symm

/-- A vertical-valued (1,1)-tensor on the pullback of the base tangent
bundle, represented by its two ordered complex arguments. -/
abbrev MixedTensor (C : BundleAtlas (B := B) (V := V) ι f T W) :=
  (x : X) → T (f x) →ₗ[ℂ] Conj (T (f x)) →ₗ[ℂ] W x

def coordinates (C : BundleAtlas (B := B) (V := V) ι f T W) (R : MixedTensor C)
    (i : ι) (x : X) (hi : x ∈ (C.chart i).source) (u : B) (b : Conj B) : V :=
  C.vertFrame i x hi (R x ((C.baseFrame i x hi).symm u)
    (toConj ((C.baseFrame i x hi).symm (ofConj b))))

/-- Smoothness of the section in the bundle frames. -/
def SmoothTensor (C : BundleAtlas (B := B) (V := V) ι f T W) (R : MixedTensor C) : Prop :=
  ∀ i (u : B) (b : Conj B), ∃ g : B × V → V,
    (∀ p ∈ (C.chart i).target, ContDiffAt ℝ ∞ g p) ∧
    ∀ x (hi : x ∈ (C.chart i).source), coordinates C R i x hi u b = g (C.chart i x)

/-- One global tensor computes the projected bracket for every smooth
lift, including lifts on smaller neighborhoods. -/
def Represents (R : MixedTensor C) : Prop :=
  ∀ i x (hi : x ∈ (C.chart i).source), ∀ U : Set (B × V),
    IsOpen U → U ⊆ (C.chart i).target → C.chart i x ∈ U →
    ∀ l : Coord01 B V, Lifts U (D.data i).d l → ∀ u b,
      coordinates C R i x hi u b = bracketValue (D.data i) l (C.chart i x) u b

def WellDefined : Prop := ∃ R : MixedTensor C, Represents D R

def HasLocalFormula (R : MixedTensor C) : Prop :=
  ∀ i x (hi : x ∈ (C.chart i).source) (u : B) (b : Conj B),
    coordinates C R i x hi u b = localValue (D.data i).n (D.data i).d (C.chart i x) u b

private def frameTensor {G H : Type*} [AddCommGroup G] [Module ℂ G]
    [AddCommGroup H] [Module ℂ H] (e : G ≃ₗ[ℂ] B) (k : H ≃ₗ[ℂ] V)
    (L : B →ₗ[ℂ] Conj B →ₗ[ℂ] V) : G →ₗ[ℂ] Conj G →ₗ[ℂ] H where
  toFun u := k.symm.toLinearMap.comp ((L (e u)).comp (conjMap e.toLinearMap))
  map_add' u v := by
    apply LinearMap.ext
    intro b
    change k.symm (L (e (u + v)) (conjMap e.toLinearMap b)) =
      k.symm (L (e u) (conjMap e.toLinearMap b)) + k.symm (L (e v) (conjMap e.toLinearMap b))
    rw [map_add, map_add, LinearMap.add_apply, map_add]
  map_smul' c u := by
    apply LinearMap.ext
    intro b
    change k.symm (L (e (c • u)) (conjMap e.toLinearMap b)) =
      c • k.symm (L (e u) (conjMap e.toLinearMap b))
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]

private def inChart (i : ι) (x : X) (hi : x ∈ (C.chart i).source) :
    T (f x) →ₗ[ℂ] Conj (T (f x)) →ₗ[ℂ] W x :=
  frameTensor (C.baseFrame i x hi) (C.vertFrame i x hi)
    (chartForm (D.data i) ((C.chart i).map_source hi))

/-- The section obtained by choosing a chart at each point. The following
coordinate theorem proves that this section is independent of the choice
whenever relative holomorphicity holds. -/
def curvature : MixedTensor C := fun x =>
  inChart D (C.frames.covers x).choose x (C.frames.covers x).choose_spec

private theorem curvature_coordinates (h : RelativelyHolomorphic D) (j : ι) (x : X)
    (hj : x ∈ (C.chart j).source) (u : B) (b : Conj B) :
    coordinates C (curvature D) j x hj u b =
      chartForm (D.data j) ((C.chart j).map_source hj) u b := by
  let i := (C.frames.covers x).choose
  have hi : x ∈ (C.chart i).source := (C.frames.covers x).choose_spec
  let e := C.baseChange i j x hi hj
  have t := form_change D h i j x hi hj (e.symm u) (toConj (e.symm (ofConj b)))
  change C.vertChange i j x hi hj
    (chartForm (D.data i) ((C.chart i).map_source hi) (e.symm u) (toConj (e.symm (ofConj b)))) =
    chartForm (D.data j) ((C.chart j).map_source hj) (e (e.symm u))
      (toConj (e (e.symm (ofConj b)))) at t
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at t
  exact t

private theorem represents_of_relative (h : RelativelyHolomorphic D) :
    Represents D (curvature D) := by
  intro i x hi U ho sub hp l hl u b
  rw [curvature_coordinates D h, bracket_value (D.data i) (C.chart i).open_target ho sub hl hp,
    h i _ (sub hp), sub_zero]

private theorem relative_of_represents {R : MixedTensor C} (h : Represents D R) :
    RelativelyHolomorphic D := by
  intro i p hp
  have point (x : X) (hi : x ∈ (C.chart i).source) : RelativeAt (D.data i).n (C.chart i x) := by
    have ht := (C.chart i).map_source hi
    apply relative_of_probes (D.data i) (C.chart i).open_target ht
    intro q u b
    have eq (r : B →ₗ[ℂ] V) := h i x hi (C.chart i).target (C.chart i).open_target
      (fun _ hz => hz) ht (liftWith (D.data i).d r) (liftWith_lifts (D.data i) r) u b
    exact (eq 0).symm.trans (eq q)
  have he := point ((C.chart i).symm p) ((C.chart i).map_target hp)
  rwa [(C.chart i).right_inv hp] at he

private theorem formula_of_represents {R : MixedTensor C} (h : Represents D R) :
    HasLocalFormula D R := by
  intro i x hi u b
  have ht := (C.chart i).map_source hi
  exact (h i x hi (C.chart i).target (C.chart i).open_target (fun _ hz => hz) ht
      (liftWith (D.data i).d 0) (liftWith_lifts (D.data i) 0) u b).trans
    (zero_lift_formula (D.data i) (C.chart i).open_target ht u b)

private theorem smooth_of_represents {R : MixedTensor C} (h : Represents D R) :
    SmoothTensor C R := by
  intro i u b
  refine ⟨smoothValue (D.data i) u b, fun p hp => smooth_value (D.data i) hp u b, ?_⟩
  intro x hi
  rw [formula_of_represents D h, ← chart_formula (D.data i) ((C.chart i).map_source hi)]
  rfl

private theorem unique_representative {R R' : MixedTensor C}
    (h : Represents D R) (h' : Represents D R') : R = R' := by
  funext x
  obtain ⟨i, hi⟩ := C.frames.covers x
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro b
  let e := C.baseFrame i x hi
  let k := C.vertFrame i x hi
  apply k.injective
  have eq := (formula_of_represents D h i x hi (e u) (toConj (e (ofConj b)))).trans
    (formula_of_represents D h' i x hi (e u) (toConj (e (ofConj b)))).symm
  change k (R x (e.symm (e u)) (toConj (e.symm (e (ofConj b))))) =
    k (R' x (e.symm (e u)) (toConj (e.symm (e (ofConj b))))) at eq
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at eq
  exact eq

/-- Lemma 2.15. Independence of the lift, the intrinsic vertical bracket
test, and the relative coordinate equations are equivalent to existence
of the global mixed curvature. The relative equations are invariant on
overlaps. The given representative has the five-term local formula
without purity or integrability assumptions. Whenever the curvature is
well-defined, its unique smooth global tensor has this formula in every
adapted chart. -/
theorem globalMixedCurvature :
    (WellDefined D ↔ LiftIndependent D) ∧
    (WellDefined D ↔ ∀ i, VerticalTest (D.data i)) ∧
    (WellDefined D ↔ ∀ i, ∀ p ∈ (C.chart i).target,
      ∀ (u : B) (w : V), dbar (gfun (D.data i).n u) p (0, w) = 0) ∧
    (∀ i j x (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source),
      RelativeAt (D.data i).n (C.chart i x) ↔ RelativeAt (D.data j).n (C.chart j x)) ∧
    (∀ i, ∀ p ∈ (C.chart i).target, ∀ (u : B) (b : Conj B),
      bracketValue (D.data i) (liftWith (D.data i).d 0) p u b =
        localValue (D.data i).n (D.data i).d p u b) ∧
    (∀ R : MixedTensor C, Represents D R → SmoothTensor C R ∧ HasLocalFormula D R) ∧
    (WellDefined D → ∃! R : MixedTensor C,
      Represents D R ∧ SmoothTensor C R ∧ HasLocalFormula D R) := by
  have criterion : WellDefined D ↔ RelativelyHolomorphic D := by
    constructor
    · rintro ⟨R, hR⟩
      exact relative_of_represents D hR
    · intro h
      exact ⟨curvature D, represents_of_relative D h⟩
  refine ⟨criterion.trans (lift_independent_iff_relative D).symm,
    ?_, criterion, relative_change D, ?_, ?_, ?_⟩
  · apply criterion.trans
    unfold RelativelyHolomorphic
    apply forall_congr'
    intro i
    exact (vertical_criterion (D.data i) (C.chart i).open_target).symm
  · intro i p hp u b
    exact zero_lift_formula (D.data i) (C.chart i).open_target hp u b
  · intro R hR
    exact ⟨smooth_of_represents D hR, formula_of_represents D hR⟩
  · intro hd
    have hr := represents_of_relative D (criterion.mp hd)
    refine ⟨curvature D, ⟨hr, smooth_of_represents D hr, formula_of_represents D hr⟩, ?_⟩
    intro R hR
    exact unique_representative D hR.1 hr

end Atlas

end NzLean.ComplexGeometry.Lemma215

end
