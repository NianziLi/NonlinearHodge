import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultOperator
import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeHolomorphicityAndCurvature
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open Complex (I I_mul_I)
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry.Lemma215 (bracketC pushVec)

namespace NzLean.Foundations.Lemma27

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-
Li–Sheng, Nonlinear harmonic bundles, arXiv:2602.13838v3, §2,
Lemma 2.7, lem:integrability_dbar and eq:lift_cond.

The adapted coordinates are those described immediately following the
lemma. The operator in each chart is the project's quotient-valued
DolbeaultOperator. Its inducedSpace is the antiholomorphic distribution.
We use the complexified real Lie bracket from Lemma215. The normal
space below is the actual quotient by inducedSpace.space.

The parent is Lemma 2.7. The construction of the moduli spaces and the
nonabelian Hodge comparison for arbitrary curve families in Theorems
1.16 and 6.32 remains separate.
-/

universe u

abbrev CP (E : Type*) := E × E

section RealPairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def turn : CP E →ₗ[ℝ] CP E where
  toFun w := (-w.2, w.1)
  map_add' := by
    intro w z
    apply Prod.ext
    · change -(w.2 + z.2) = -w.2 + -z.2
      abel
    · rfl
  map_smul' := by
    intro r w
    exact Prod.ext (smul_neg r w.2).symm rfl

def scaleC (c : ℂ) : CP E →ₗ[ℝ] CP E :=
  c.re • LinearMap.id + c.im • turn

def push (T : E →L[ℝ] E) : CP E →ₗ[ℝ] CP E where
  toFun := pushVec T
  map_add' w z := Prod.ext (map_add T w.1 z.1) (map_add T w.2 z.2)
  map_smul' r w := Prod.ext (map_smul T r w.1) (map_smul T r w.2)

private theorem push_turn (T : E →L[ℝ] E) (w : CP E) :
    push T (turn w) = turn (push T w) :=
  Prod.ext (map_neg T w.2) rfl

private theorem push_scale (T : E →L[ℝ] E) (c : ℂ) (w : CP E) :
    push T (scaleC c w) = scaleC c (push T w) := by
  change push T (c.re • w + c.im • turn w) =
    c.re • push T w + c.im • turn (push T w)
  rw [map_add, map_smul, map_smul, push_turn]

end RealPairs

section SplitCoordinates

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private theorem real_action (r : ℝ) (v : E) : (r : ℂ) • v = r • v :=
  IsScalarTower.algebraMap_smul ℂ r v

private theorem I_real (r : ℝ) (v : E) : I • (r • v) = r • (I • v) := by
  rw [← real_action r v, ← real_action r (I • v), smul_smul, smul_smul, mul_comm]

private theorem complex_action (c : ℂ) (v : E) :
    c.re • v + c.im • (I • v) = c • v := by
  rw [← real_action c.re v, ← real_action c.im (I • v), smul_smul,
    ← add_smul, Complex.re_add_im]

/-- The pair (v,w) represents v + i w in the complexified real tangent. -/
def encode : CP E →+ SplitComplexification E where
  toFun w := (w.1 + I • w.2, toConj (w.1 - I • w.2))
  map_zero' := by
    apply Prod.ext
    · change (0 : E) + I • (0 : E) = 0
      simp
    · change (0 : E) - I • (0 : E) = 0
      simp
  map_add' := by
    intro w z
    apply Prod.ext
    · change w.1 + z.1 + I • (w.2 + z.2) =
        w.1 + I • w.2 + (z.1 + I • z.2)
      rw [smul_add]
      abel
    · change w.1 + z.1 - I • (w.2 + z.2) =
        w.1 - I • w.2 + (z.1 - I • z.2)
      rw [smul_add]
      abel

private theorem encode_real (r : ℝ) (w : CP E) :
    encode (r • w) = (r : ℂ) • encode w := by
  apply Prod.ext
  · change r • w.1 + I • (r • w.2) = (r : ℂ) • (w.1 + I • w.2)
    rw [real_action, smul_add, I_real]
  · change r • w.1 - I • (r • w.2) =
      starRingEnd ℂ (r : ℂ) • (w.1 - I • w.2)
    rw [Complex.conj_ofReal, real_action, smul_sub, I_real]

private theorem encode_turn (w : CP E) : encode (turn w) = I • encode w := by
  apply Prod.ext
  · change -w.2 + I • w.1 = I • (w.1 + I • w.2)
    rw [smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm]
  · change -w.2 - I • w.1 = starRingEnd ℂ I • (w.1 - I • w.2)
    rw [Complex.conj_I, neg_smul, smul_sub, smul_smul, I_mul_I, neg_one_smul]
    abel

private theorem encode_scale (c : ℂ) (w : CP E) :
    encode (scaleC c w) = c • encode w := by
  change encode (c.re • w + c.im • turn w) = _
  rw [map_add, encode_real, encode_real, encode_turn, smul_smul,
    ← add_smul, Complex.re_add_im]

def joinPair (v w : E) : CP E :=
  ((2 : ℝ)⁻¹ • (v + w), (-I) • ((2 : ℝ)⁻¹ • (v - w)))

private theorem half_double (v : E) : (2 : ℝ)⁻¹ • (v + v) = v := by
  rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem encode_join (v w : E) :
    encode (joinPair v w) = (v, toConj w) := by
  apply Prod.ext
  · change (2 : ℝ)⁻¹ • (v + w) + I • ((-I) • ((2 : ℝ)⁻¹ • (v - w))) = v
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, ← smul_add,
      show v + w + (v - w) = v + v by abel, half_double]
  · change (2 : ℝ)⁻¹ • (v + w) - I • ((-I) • ((2 : ℝ)⁻¹ • (v - w))) = w
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, ← smul_sub,
      show v + w - (v - w) = w + w by abel, half_double]

private theorem join_encode (w : CP E) :
    joinPair (encode w).1 (ofConj (encode w).2) = w := by
  apply Prod.ext
  · change (2 : ℝ)⁻¹ • (w.1 + I • w.2 + (w.1 - I • w.2)) = w.1
    rw [show w.1 + I • w.2 + (w.1 - I • w.2) = w.1 + w.1 by abel, half_double]
  · change (-I) • ((2 : ℝ)⁻¹ • (w.1 + I • w.2 - (w.1 - I • w.2))) = w.2
    rw [show w.1 + I • w.2 - (w.1 - I • w.2) = I • w.2 + I • w.2 by abel,
      half_double, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

private theorem encode_injective :
    Function.Injective (encode : CP E →+ SplitComplexification E) := by
  intro u v h
  calc
    u = joinPair (encode u).1 (ofConj (encode u).2) := (join_encode u).symm
    _ = joinPair (encode v).1 (ofConj (encode v).2) := by rw [h]
    _ = v := join_encode v

private theorem smooth_join {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {v w : Z → E} {z : Z} (hv : ContDiffAt ℝ ∞ v z) (hw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (fun p => joinPair (v p) (w p)) z := by
  have h : ContDiffAt ℝ ∞ (fun _ : Z => (2 : ℝ)⁻¹) z := contDiffAt_const
  let J : E →L[ℝ] E := ((-I) • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hj : ContDiffAt ℝ ∞ J ((2 : ℝ)⁻¹ • (v z - w z)) := J.contDiff.contDiffAt
  exact (h.smul (hv.add hw)).prodMk (hj.comp z (h.smul (hv.sub hw)))

end SplitCoordinates

section Calculus

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem smooth_derivative {g : E → F} {p : E} (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fderiv ℝ g) p := by
  apply hg.fderiv_right
  all_goals simp

private theorem derivative_apply {A : E → F →L[ℝ] G} {Y : E → F} {p : E}
    (hA : DifferentiableAt ℝ A p) (hY : DifferentiableAt ℝ Y p) (v : E) :
    fderiv ℝ (fun q => A q (Y q)) p v =
      A p (fderiv ℝ Y p v) + fderiv ℝ A p v (Y p) := by
  have e := DFunLike.congr_fun (hA.hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv v
  refine e.trans ?_
  first | rfl | exact add_comm _ _

private theorem derivative_fst {Y : E → CP E} {p : E}
    (hY : DifferentiableAt ℝ Y p) (v : E) :
    fderiv ℝ (fun q => (Y q).1) p v = (fderiv ℝ Y p v).1 :=
  DFunLike.congr_fun hY.hasFDerivAt.fst.fderiv v

private theorem derivative_snd {Y : E → CP E} {p : E}
    (hY : DifferentiableAt ℝ Y p) (v : E) :
    fderiv ℝ (fun q => (Y q).2) p v = (fderiv ℝ Y p v).2 :=
  DFunLike.congr_fun hY.hasFDerivAt.snd.fderiv v

private def diffC (Y : E → CP E) (p : E) (u : CP E) : CP E :=
  fderiv ℝ Y p u.1 + turn (fderiv ℝ Y p u.2)

private theorem bracket_formula {Y Z : E → CP E} {p : E}
    (hY : DifferentiableAt ℝ Y p) (hZ : DifferentiableAt ℝ Z p) :
    bracketC Y Z p = diffC Z p (Y p) - diffC Y p (Z p) := by
  simp only [bracketC, VectorField.lieBracket, derivative_fst hY, derivative_snd hY,
    derivative_fst hZ, derivative_snd hZ]
  apply Prod.ext
  · change (fderiv ℝ Z p (Y p).1).1 - (fderiv ℝ Y p (Z p).1).1 -
        ((fderiv ℝ Z p (Y p).2).2 - (fderiv ℝ Y p (Z p).2).2) =
      ((fderiv ℝ Z p (Y p).1).1 + -(fderiv ℝ Z p (Y p).2).2) -
        ((fderiv ℝ Y p (Z p).1).1 + -(fderiv ℝ Y p (Z p).2).2)
    abel
  · change (fderiv ℝ Z p (Y p).1).2 - (fderiv ℝ Y p (Z p).2).1 +
        ((fderiv ℝ Z p (Y p).2).1 - (fderiv ℝ Y p (Z p).1).2) =
      ((fderiv ℝ Z p (Y p).1).2 + (fderiv ℝ Z p (Y p).2).1) -
        ((fderiv ℝ Y p (Z p).1).2 + (fderiv ℝ Y p (Z p).2).1)
    abel

private theorem smooth_diffC {Y Z : E → CP E} {p : E}
    (hY : ContDiffAt ℝ ∞ Y p) (hZ : ContDiffAt ℝ ∞ Z p) :
    ContDiffAt ℝ ∞ (fun q => diffC Y q (Z q)) p := by
  have h := smooth_derivative hY
  have h₂ := h.clm_apply hZ.snd
  exact (h.clm_apply hZ.fst).add (h₂.snd.neg.prodMk h₂.fst)

private theorem smooth_bracket {Y Z : E → CP E} {p : E}
    (hY : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ Y q)
    (hZ : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ Z q) :
    ContDiffAt ℝ ∞ (bracketC Y Z) p := by
  refine ((smooth_diffC hZ.self_of_nhds hY.self_of_nhds).sub
    (smooth_diffC hY.self_of_nhds hZ.self_of_nhds)).congr_of_eventuallyEq ?_
  filter_upwards [hY, hZ] with q hy hz
  exact bracket_formula (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))

private def pushed (g : E → E) (Y : E → CP E) (q : E) : CP E :=
  push (fderiv ℝ g q) (Y q)

private theorem pushed_diff {g : E → E} {Y : E → CP E} {p : E}
    (hg : ContDiffAt ℝ ∞ g p) (hY : DifferentiableAt ℝ Y p) :
    DifferentiableAt ℝ (pushed g Y) p := by
  have hd := (smooth_derivative hg).differentiableAt (by simp)
  exact (hd.clm_apply hY.fst).prodMk (hd.clm_apply hY.snd)

private theorem pushed_derivative {g : E → E} {Y : E → CP E} {p : E}
    (hg : ContDiffAt ℝ ∞ g p) (hY : DifferentiableAt ℝ Y p) (v : E) :
    fderiv ℝ (pushed g Y) p v =
      push (fderiv ℝ g p) (fderiv ℝ Y p v) +
      push (fderiv ℝ (fderiv ℝ g) p v) (Y p) := by
  have hd := (smooth_derivative hg).differentiableAt (by simp)
  have ht := pushed_diff hg hY
  apply Prod.ext
  · rw [← derivative_fst ht]
    have h₁ : DifferentiableAt ℝ (fun z => (Y z).1) p := hY.fst
    have e := derivative_apply hd h₁ v
    rw [derivative_fst hY] at e
    exact e
  · rw [← derivative_snd ht]
    have h₂ : DifferentiableAt ℝ (fun z => (Y z).2) p := hY.snd
    have e := derivative_apply hd h₂ v
    rw [derivative_snd hY] at e
    exact e

private def correction (g : E → E) (p : E) (u v : CP E) : CP E :=
  push (fderiv ℝ (fderiv ℝ g) p u.1) v +
    turn (push (fderiv ℝ (fderiv ℝ g) p u.2) v)

private theorem correction_symm {g : E → E} {p : E}
    (hg : ContDiffAt ℝ ∞ g p) (u v : CP E) :
    correction g p u v = correction g p v u := by
  let A := fderiv ℝ (fderiv ℝ g) p
  have h (a b : E) : A a b = A b a :=
    (hg.isSymmSndFDerivAt (by simp)) a b
  apply Prod.ext
  · change A u.1 v.1 + -(A u.2 v.2) = A v.1 u.1 + -(A v.2 u.2)
    rw [h u.1 v.1, h u.2 v.2]
  · change A u.1 v.2 + A u.2 v.1 = A v.1 u.2 + A v.2 u.1
    rw [h u.1 v.2, h u.2 v.1, add_comm]

private theorem pushed_diffC {g : E → E} {Y : E → CP E} {p : E}
    (hg : ContDiffAt ℝ ∞ g p) (hY : DifferentiableAt ℝ Y p) (u : CP E) :
    diffC (pushed g Y) p u =
      push (fderiv ℝ g p) (diffC Y p u) + correction g p u (Y p) := by
  simp only [diffC, pushed_derivative hg hY, correction, map_add, push_turn]
  abel

/-- The second derivative of a change of chart cancels in the bracket. -/
private theorem bracket_change {g : E → E} {Y Z : E → CP E} {p : E}
    (hg : ContDiffAt ℝ ∞ g p) (hY : DifferentiableAt ℝ Y p)
    (hZ : DifferentiableAt ℝ Z p) :
    push (fderiv ℝ g p) (bracketC Y Z p) =
      diffC (pushed g Z) p (Y p) - diffC (pushed g Y) p (Z p) := by
  rw [bracket_formula hY hZ, map_sub, pushed_diffC hg hZ, pushed_diffC hg hY,
    correction_symm hg (Y p) (Z p)]
  abel

end Calculus

section LeviForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private def direction (A : E →L[ℝ] CP E →L[ℝ] E) (u v : CP E) : E :=
  A u.1 v + I • A u.2 v

/-- The projected bracket in a local quotient frame. -/
def levi (P : E → CP E →L[ℝ] E) (p : E) (u v : CP E) : E :=
  direction (fderiv ℝ P p) v u - direction (fderiv ℝ P p) u v

private theorem levi_skew (P : E → CP E →L[ℝ] E) (p : E) (u v : CP E) :
    levi P p u v = -levi P p v u := by
  unfold levi
  abel

private theorem levi_add (P : E → CP E →L[ℝ] E) (p : E) (u v w : CP E) :
    levi P p (u + v) w = levi P p u w + levi P p v w := by
  simp only [levi, direction, show (u + v).1 = u.1 + v.1 from rfl,
    show (u + v).2 = u.2 + v.2 from rfl, map_add,
    ContinuousLinearMap.add_apply, smul_add]
  abel

private theorem levi_add_right (P : E → CP E →L[ℝ] E) (p : E) (w u v : CP E) :
    levi P p w (u + v) = levi P p w u + levi P p w v := by
  rw [levi_skew P p w (u + v), levi_add, levi_skew P p w u, levi_skew P p w v]
  abel

private theorem levi_real (P : E → CP E →L[ℝ] E) (p : E) (r : ℝ) (u v : CP E) :
    levi P p (r • u) v = r • levi P p u v := by
  simp only [levi, direction, show (r • u).1 = r • u.1 from rfl,
    show (r • u).2 = r • u.2 from rfl, map_smul,
    ContinuousLinearMap.smul_apply, I_real, smul_add, smul_sub]

private theorem derivative_turn {P : E → CP E →L[ℝ] E} {p : E}
    (hP : DifferentiableAt ℝ P p)
    (hI : ∀ q u, P q (turn u) = I • P q u) (v : E) (u : CP E) :
    fderiv ℝ P p v (turn u) = I • fderiv ℝ P p v u := by
  have hc (w : CP E) : DifferentiableAt ℝ (fun _ : E => w) p := by
    apply differentiableAt_const
  have hev (w : CP E) : fderiv ℝ (fun q => P q w) p v = fderiv ℝ P p v w := by
    rw [derivative_apply hP (hc w)]
    simp
  let J : E →L[ℝ] E := (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have he : (fun q => P q (turn u)) = J ∘ (fun q => P q u) :=
    funext fun q => hI q u
  have hd : DifferentiableAt ℝ (fun q => P q u) p := hP.clm_apply (hc u)
  rw [← hev (turn u), ← hev u, he]
  exact DFunLike.congr_fun (J.hasFDerivAt.comp p hd.hasFDerivAt).fderiv v

private theorem levi_turn {P : E → CP E →L[ℝ] E} {p : E}
    (hP : DifferentiableAt ℝ P p)
    (hI : ∀ q u, P q (turn u) = I • P q u) (u v : CP E) :
    levi P p (turn u) v = I • levi P p u v := by
  simp only [levi, direction, show (turn u).1 = -u.2 from rfl,
    show (turn u).2 = u.1 from rfl, derivative_turn hP hI, map_neg,
    ContinuousLinearMap.neg_apply, smul_add, smul_sub, smul_smul,
    I_mul_I, neg_one_smul]
  abel

private theorem levi_scale {P : E → CP E →L[ℝ] E} {p : E}
    (hP : DifferentiableAt ℝ P p)
    (hI : ∀ q u, P q (turn u) = I • P q u) (c : ℂ) (u v : CP E) :
    levi P p (scaleC c u) v = c • levi P p u v := by
  change levi P p (c.re • u + c.im • turn u) v = _
  rw [levi_add, levi_real, levi_real, levi_turn hP hI, complex_action]

private theorem kernel_diff {g : E → E} {P : E → CP E →L[ℝ] E}
    {Y : E → CP E} {p : E} (hg : DifferentiableAt ℝ g p)
    (hP : DifferentiableAt ℝ P (g p))
    (hI : ∀ u, P (g p) (turn u) = I • P (g p) u)
    (hY : DifferentiableAt ℝ Y p)
    (hm : ∀ᶠ q in 𝓝 p, P (g q) (Y q) = 0) (u : CP E) :
    P (g p) (diffC Y p u) =
      -direction (fderiv ℝ P (g p)) (push (fderiv ℝ g p) u) (Y p) := by
  have hc : DifferentiableAt ℝ (fun q => P (g q)) p := hP.comp p hg
  have he : (fun q => P (g q) (Y q)) =ᶠ[𝓝 p] (fun _ => (0 : E)) := hm
  have hd (v : E) : fderiv ℝ (fun q => P (g q)) p v =
      fderiv ℝ P (g p) (fderiv ℝ g p v) :=
    DFunLike.congr_fun (hP.hasFDerivAt.comp p hg.hasFDerivAt).fderiv v
  have h (v : E) : P (g p) (fderiv ℝ Y p v) =
      -fderiv ℝ P (g p) (fderiv ℝ g p v) (Y p) := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← hd v, ← derivative_apply hc hY v,
      he.fderiv_eq]
    simp
  change P (g p) (fderiv ℝ Y p u.1 + turn (fderiv ℝ Y p u.2)) =
    -(fderiv ℝ P (g p) (fderiv ℝ g p u.1) (Y p) +
      I • fderiv ℝ P (g p) (fderiv ℝ g p u.2) (Y p))
  rw [map_add, hI, h, h, smul_neg]
  abel

private theorem projected_change {g : E → E} {P : E → CP E →L[ℝ] E}
    {Y Z : E → CP E} {p : E} (hg : ContDiffAt ℝ ∞ g p)
    (hP : DifferentiableAt ℝ P (g p))
    (hI : ∀ u, P (g p) (turn u) = I • P (g p) u)
    (hY : DifferentiableAt ℝ Y p) (hZ : DifferentiableAt ℝ Z p)
    (hy : ∀ᶠ q in 𝓝 p, P (g q) (pushed g Y q) = 0)
    (hz : ∀ᶠ q in 𝓝 p, P (g q) (pushed g Z q) = 0) :
    P (g p) (push (fderiv ℝ g p) (bracketC Y Z p)) =
      levi P (g p) (push (fderiv ℝ g p) (Y p)) (push (fderiv ℝ g p) (Z p)) := by
  have hd := hg.differentiableAt (by simp)
  rw [bracket_change hg hY hZ, map_sub,
    kernel_diff hd hP hI (pushed_diff hg hZ) hz,
    kernel_diff hd hP hI (pushed_diff hg hY) hy]
  unfold pushed levi
  abel

/-- Differentiating P(q)Y(q)=0 shows that the projected bracket depends
only on the two values at p. -/
private theorem projected_bracket {P : E → CP E →L[ℝ] E}
    {Y Z : E → CP E} {p : E} (hP : DifferentiableAt ℝ P p)
    (hI : ∀ u, P p (turn u) = I • P p u)
    (hY : DifferentiableAt ℝ Y p) (hZ : DifferentiableAt ℝ Z p)
    (hy : ∀ᶠ q in 𝓝 p, P q (Y q) = 0)
    (hz : ∀ᶠ q in 𝓝 p, P q (Z q) = 0) :
    P p (bracketC Y Z p) = levi P p (Y p) (Z p) := by
  have aux (W : E → CP E) (hw : ∀ᶠ q in 𝓝 p, P q (W q) = 0) :
      ∀ᶠ q in 𝓝 p, P (id q) (pushed id W q) = 0 := by
    filter_upwards [hw] with q h
    unfold pushed
    rw [fderiv_id]
    exact h
  have e := projected_change (g := id) (P := P) (p := p) (Y := Y) (Z := Z)
    contDiffAt_id hP hI hY hZ (aux Y hy) (aux Z hz)
  rw [fderiv_id] at e
  exact e

end LeviForm

/- The exterior square is presented as the tensor square modulo the
span of the pure diagonal tensors. -/
section ExteriorSquare

variable (U : Type*) [AddCommGroup U] [Module ℂ U]

def diagonalRelations : Submodule ℂ (TensorProduct ℂ U U) :=
  Submodule.span ℂ (Set.range fun u : U => TensorProduct.tmul ℂ u u)

abbrev Square := TensorProduct ℂ U U ⧸ diagonalRelations U

variable {U} {W : Type*} [AddCommGroup W] [Module ℂ W]

def wedge (a b : U) : Square U :=
  (diagonalRelations U).mkQ (TensorProduct.tmul ℂ a b)

private def descendSquare (k : U → U → W)
    (ha : ∀ a b t, k (a + b) t = k a t + k b t)
    (hs : ∀ (c : ℂ) a t, k (c • a) t = c • k a t)
    (hd : ∀ a, k a a = 0) (hf : ∀ a b, k a b = -k b a) :
    Square U →ₗ[ℂ] W := by
  let b : U →ₗ[ℂ] U →ₗ[ℂ] W :=
    { toFun := fun a =>
        { toFun := k a
          map_add' := by
            intro x y
            rw [hf a (x + y), ha, hf a x, hf a y]
            abel
          map_smul' := by
            intro c x
            change k a (c • x) = c • k a x
            rw [hf a (c • x), hs, hf a x, smul_neg] }
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro t
        exact ha x y t
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro t
        exact hs c x t }
  refine (diagonalRelations U).liftQ (TensorProduct.lift b) ?_
  unfold diagonalRelations
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact hd a

private theorem square_zero (F : Square U →ₗ[ℂ] W)
    (h : ∀ a b, F (wedge a b) = 0) : F = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := (diagonalRelations U).mkQ_surjective x
  change F ((diagonalRelations U).mkQ t) = 0
  refine TensorProduct.inductionOn
    (motive := fun z : TensorProduct ℂ U U => F ((diagonalRelations U).mkQ z) = 0)
    t ?_ ?_
  · intro a b
    exact h a b
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, zero_add]

end ExteriorSquare

abbrev PointOp (B V : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  DolbeaultOperator (LinearMap.fst ℂ B V)

section Fibres

variable {B V : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

def basePart (w : CP (B × V)) : Conj B := toConj (w.1.1 - I • w.2.1)

def fiberQuot : CP (B × V) →+ QuotientModel (B × V) B :=
  (quotientProjection (LinearMap.fst ℂ B V)).toAddMonoidHom.comp encode

private theorem fiberQuot_real (r : ℝ) (w : CP (B × V)) :
    fiberQuot (r • w) = (r : ℂ) • fiberQuot w := by
  change quotientProjection (LinearMap.fst ℂ B V) (encode (r • w)) =
    (r : ℂ) • quotientProjection (LinearMap.fst ℂ B V) (encode w)
  rw [encode_real, map_smul]

def barSpace (d : PointOp B V) : Submodule ℂ (SplitComplexification (B × V)) :=
  (DolbeaultOperator.inducedSpace (df := LinearMap.fst ℂ B V)
    (onto := fun b => ⟨(b, 0), rfl⟩) (d := d)).space

abbrev Normal (d : PointOp B V) := SplitComplexification (B × V) ⧸ barSpace d

def splitTest (d : PointOp B V) : SplitComplexification (B × V) →ₗ[ℂ] B × V :=
  LinearMap.fst ℂ (B × V) (Conj (B × V)) -
    (LinearMap.fst ℂ (B × V) (Conj B)).comp
      (d.val.comp ((conjMap (LinearMap.fst ℂ B V)).comp
        (LinearMap.snd ℂ (B × V) (Conj (B × V)))))

private theorem barSpace_iff (d : PointOp B V) (w : SplitComplexification (B × V)) :
    w ∈ barSpace d ↔ splitTest d w = 0 := by
  change quotientProjection (LinearMap.fst ℂ B V) w ∈ LinearMap.range d.val ↔
    w.1 - (d.val (conjMap (LinearMap.fst ℂ B V) w.2)).1 = 0
  rw [LinearMap.mem_range, sub_eq_zero]
  constructor
  · rintro ⟨b, h⟩
    have hb : b = conjMap (LinearMap.fst ℂ B V) w.2 :=
      (d.property.2 b).symm.trans (congrArg Prod.snd h)
    rw [← hb]
    exact (congrArg Prod.fst h).symm
  · intro h
    exact ⟨conjMap (LinearMap.fst ℂ B V) w.2,
      Prod.ext h.symm (d.property.2 _)⟩

/-- The quotient projection in the holomorphic coordinate frame. -/
def normalTest (d : PointOp B V) : CP (B × V) →L[ℝ] B × V :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun w => splitTest d (encode w)
       map_add' := by
         intro w z
         rw [map_add, map_add]
       map_smul' := by
         intro r w
         change splitTest d (encode (r • w)) = r • splitTest d (encode w)
         rw [encode_real, map_smul, real_action] } : CP (B × V) →ₗ[ℝ] B × V)

private theorem normal_turn (d : PointOp B V) (w : CP (B × V)) :
    normalTest d (turn w) = I • normalTest d w := by
  change splitTest d (encode (turn w)) = I • splitTest d (encode w)
  rw [encode_turn, map_smul]

private theorem lift_iff (d : PointOp B V) (w : CP (B × V)) (b : Conj B) :
    fiberQuot w = d.val b ↔ normalTest d w = 0 ∧ basePart w = b := by
  change (w.1 + I • w.2, basePart w) = d.val b ↔
    w.1 + I • w.2 - (d.val (basePart w)).1 = 0 ∧ basePart w = b
  rw [sub_eq_zero]
  constructor
  · intro h
    have hb : basePart w = b := (congrArg Prod.snd h).trans (d.property.2 b)
    refine ⟨?_, hb⟩
    rw [hb]
    exact congrArg Prod.fst h
  · rintro ⟨h, rfl⟩
    exact Prod.ext h (d.property.2 _).symm

private theorem splitTest_inl (d : PointOp B V) (v : B × V) :
    splitTest d (v, 0) = v := by
  change v - (d.val (conjMap (LinearMap.fst ℂ B V) 0)).1 = v
  rw [map_zero, map_zero]
  exact sub_zero v

private theorem quotient_eq (d : PointOp B V) (u v : SplitComplexification (B × V)) :
    (barSpace d).mkQ u = (barSpace d).mkQ v ↔ splitTest d u = splitTest d v := by
  have h : (barSpace d).mkQ (u - v) = 0 ↔ splitTest d (u - v) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, barSpace_iff]
  simpa only [map_sub, sub_eq_zero] using h

def normalClass (d : PointOp B V) : (B × V) →ₗ[ℂ] Normal d :=
  (barSpace d).mkQ.comp (LinearMap.inl ℂ (B × V) (Conj (B × V)))

def classOf (d : PointOp B V) (w : CP (B × V)) : Normal d :=
  (barSpace d).mkQ (encode w)

private theorem class_eq (d : PointOp B V) (w z : CP (B × V)) :
    classOf d w = classOf d z ↔ normalTest d w = normalTest d z :=
  quotient_eq d (encode w) (encode z)

private theorem class_projection (d : PointOp B V) (w : CP (B × V)) :
    classOf d w = normalClass d (normalTest d w) := by
  change (barSpace d).mkQ (encode w) = (barSpace d).mkQ (normalTest d w, 0)
  apply (quotient_eq d _ _).mpr
  rw [splitTest_inl]
  rfl

private theorem normalClass_zero (d : PointOp B V) (v : B × V) :
    normalClass d v = 0 ↔ v = 0 := by
  change (barSpace d).mkQ (v, 0) = 0 ↔ v = 0
  simpa only [map_zero, splitTest_inl] using quotient_eq d (v, 0) 0

private theorem class_zero (d : PointOp B V) (w : CP (B × V)) :
    classOf d w = 0 ↔ normalTest d w = 0 := by
  rw [class_projection, normalClass_zero]

/-- The local splitting with zero conjugate vertical coordinate. -/
def graphLift (d : PointOp B V) (b : Conj B) : CP (B × V) :=
  joinPair (d.val b).1 (ofConj b, 0)

private theorem graph_encoded (d : PointOp B V) (b : Conj B) :
    encode (graphLift d b) = ((d.val b).1, conjMap (LinearMap.inl ℂ B V) b) :=
  encode_join _ _

private theorem graph_quot (d : PointOp B V) (b : Conj B) :
    fiberQuot (graphLift d b) = d.val b := by
  change quotientProjection (LinearMap.fst ℂ B V) (encode (graphLift d b)) = d.val b
  rw [graph_encoded]
  exact Prod.ext rfl (d.property.2 b).symm

private theorem graph_add (d : PointOp B V) (a b : Conj B) :
    graphLift d (a + b) = graphLift d a + graphLift d b := by
  apply encode_injective
  rw [map_add, graph_encoded, graph_encoded, graph_encoded]
  have h := congrArg (fun q : QuotientModel (B × V) B => q.1) (map_add d.val a b)
  exact Prod.ext h (map_add (conjMap (LinearMap.inl ℂ B V)) a b)

private theorem graph_scale (d : PointOp B V) (c : ℂ) (b : Conj B) :
    graphLift d (c • b) = scaleC c (graphLift d b) := by
  apply encode_injective
  rw [encode_scale, graph_encoded, graph_encoded]
  have h := congrArg (fun q : QuotientModel (B × V) B => q.1) (map_smul d.val c b)
  exact Prod.ext h (map_smul (conjMap (LinearMap.inl ℂ B V)) c b)

private theorem graph_coefficient (d : PointOp B V) (b : Conj B) :
    (d.val b).1 = -normalTest d (joinPair 0 (ofConj b, 0)) := by
  change (d.val b).1 = -splitTest d (encode (joinPair 0 (ofConj b, 0)))
  rw [encode_join]
  change (d.val b).1 = -(0 - (d.val b).1)
  rw [zero_sub, neg_neg]

private theorem graph_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {d : Z → PointOp B V} {b : Z → Conj B} {p : Z}
    (hd : ContDiffAt ℝ ∞ (fun z => normalTest (d z)) p)
    (hb : ContDiffAt ℝ ∞ (fun z => ofConj (b z)) p) :
    ContDiffAt ℝ ∞ (fun z => graphLift (d z) (b z)) p := by
  have hv : ContDiffAt ℝ ∞ (fun z => (ofConj (b z), (0 : V))) p :=
    hb.prodMk contDiffAt_const
  have hz : ContDiffAt ℝ ∞ (fun _ : Z => (0 : B × V)) p := contDiffAt_const
  have h : ContDiffAt ℝ ∞ (fun z => ((d z).val (b z)).1) p := by
    refine (hd.clm_apply (smooth_join hz hv)).neg.congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun z => graph_coefficient (d z) (b z)
  exact smooth_join h hv

end Fibres

/-- A smooth fiber bundle with adapted complex coordinates. The real
local trivializations cover entire inverse images of base neighborhoods.
Their smoothness is written componentwise, with product coordinates
for the inverse map. The adapted charts can be smaller, with holomorphic
changes on fibers. The usual Hausdorff and countability hypotheses on
the total manifold allow smooth partitions of unity. -/
structure Fibration (B V : Type u) (M ι : Type*) {X S : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) ∞ S]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [IsManifold 𝓘(ℝ, B × V) ∞ X] [T2Space X] [SigmaCompactSpace X]
    (f : X → S) where
  trivializations : ∀ s : S, ∃ (U : Set S) (t : OpenPartialHomeomorph X (S × M)),
    s ∈ U ∧ IsOpen U ∧ t.source = {x | f x ∈ U} ∧
    t.target = {y | y.1 ∈ U} ∧
    (∀ x ∈ t.source, (t x).1 = f x ∧
      ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ (fun z => (t z).1) x ∧
      ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, V) ∞ (fun z => (t z).2) x) ∧
    ∀ y ∈ t.target,
      ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
        (fun p : B × V => t.symm
          ((chartAt B y.1).symm p.1, (chartAt V y.2).symm p.2))
        (chartAt B y.1 y.1, chartAt V y.2 y.2)
  chart : ι → OpenPartialHomeomorph X (B × V)
  base : ι → OpenPartialHomeomorph S B
  covers : ∀ x, ∃ i, x ∈ (chart i).source
  projects : ∀ i x, x ∈ (chart i).source →
    f x ∈ (base i).source ∧ (chart i x).1 = base i (f x)
  toChart : ∀ i x, x ∈ (chart i).source →
    ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ (chart i) x
  fromChart : ∀ i p, p ∈ (chart i).target →
    ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ (chart i).symm p
  baseTo : ∀ i s, s ∈ (base i).source →
    ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, B) ∞ (base i) s
  baseFrom : ∀ i b, b ∈ (base i).target →
    ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, B) ∞ (base i).symm b
  fiberHolomorphic : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    DifferentiableAt ℂ
      (fun v : V => (chart j ((chart i).symm ((chart i x).1, v))).2) (chart i x).2

variable {B V : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {M ι X S : Type*}
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) ∞ S]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [IsManifold 𝓘(ℝ, B × V) ∞ X] [T2Space X] [SigmaCompactSpace X]
  {f : X → S}

namespace Fibration

variable (C : Fibration B V M ι f)

def move (i j : ι) (p : B × V) : B × V := C.chart j ((C.chart i).symm p)

def baseMove (i j : ι) (b : B) : B := C.base j ((C.base i).symm b)

def tangent (i j : ι) (x : X) : (B × V) →L[ℝ] B × V :=
  fderiv ℝ (C.move i j) (C.chart i x)

def along (i j : ι) (x : X) : B →L[ℂ] B :=
  fderiv ℂ (C.baseMove i j) (C.chart i x).1

def baseD (i j : ι) (x : X) : Conj B →ₗ[ℂ] Conj B :=
  conjMap (C.along i j x).toLinearMap

private theorem back (i : ι) (x : X) (hi : x ∈ (C.chart i).source) :
    Tendsto (C.chart i).symm (𝓝 (C.chart i x)) (𝓝 x) := by
  have h : ContinuousAt (C.chart i).symm (C.chart i x) :=
    (C.chart i).symm.continuousOn.continuousAt
      ((C.chart i).open_target.mem_nhds ((C.chart i).map_source hi))
  unfold ContinuousAt at h
  rwa [(C.chart i).left_inv hi] at h

private theorem around (i : ι) (x : X) (hi : x ∈ (C.chart i).source) :
    ∀ᶠ p in 𝓝 (C.chart i x), (C.chart i).symm p ∈ (C.chart i).source ∧
      C.chart i ((C.chart i).symm p) = p := by
  filter_upwards [(C.chart i).open_target.mem_nhds ((C.chart i).map_source hi)] with p hp
  exact ⟨(C.chart i).map_target hp, (C.chart i).right_inv hp⟩

private theorem near (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) :
    ∀ᶠ p in 𝓝 (C.chart i x), (C.chart i).symm p ∈ (C.chart j).source :=
  (C.back i x hi).eventually ((C.chart j).open_source.mem_nhds hj)

private theorem move_at (i j : ι) (x : X) (hi : x ∈ (C.chart i).source) :
    C.move i j (C.chart i x) = C.chart j x := by
  unfold move
  rw [(C.chart i).left_inv hi]

private theorem move_smooth (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) :
    ContDiffAt ℝ ∞ (C.move i j) (C.chart i x) := by
  have h : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ (C.chart j)
      ((C.chart i).symm (C.chart i x)) := by
    rw [(C.chart i).left_inv hi]
    exact C.toChart j x hj
  exact contMDiffAt_iff_contDiffAt.mp
    (h.comp _ (C.fromChart i _ ((C.chart i).map_source hi)))

private theorem base_diff (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) :
    DifferentiableAt ℂ (C.baseMove i j) (C.chart i x).1 := by
  have h₁ := C.projects i x hi
  have h₂ := C.projects j x hj
  rw [h₁.2]
  have h : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, B) ∞ (C.base j)
      ((C.base i).symm (C.base i (f x))) := by
    rw [(C.base i).left_inv h₁.1]
    exact C.baseTo j _ h₂.1
  exact (contMDiffAt_iff_contDiffAt.mp
    (h.comp _ (C.baseFrom i _ ((C.base i).map_source h₁.1)))).differentiableAt (by simp)

/-- Differentiate the projection law in the real adapted charts. -/
private theorem first_tangent (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (v : B × V) :
    (C.tangent i j x v).1 = C.along i j x v.1 := by
  have he : (fun p => (C.move i j p).1) =ᶠ[𝓝 (C.chart i x)]
      (fun p => C.baseMove i j p.1) := by
    filter_upwards [C.around i x hi, C.near i j x hi hj] with p hp hjp
    change (C.chart j ((C.chart i).symm p)).1 = C.base j ((C.base i).symm p.1)
    rw [(C.projects j _ hjp).2]
    have h := C.projects i _ hp.1
    rw [hp.2] at h
    rw [h.2, (C.base i).left_inv h.1]
  have ha := (C.move_smooth i j x hi hj).differentiableAt (by simp)
  have hb := C.base_diff i j x hi hj
  have hf : HasFDerivAt (fun p : B × V => p.1)
      (ContinuousLinearMap.fst ℝ B V) (C.chart i x) :=
    (ContinuousLinearMap.fst ℝ B V).hasFDerivAt
  have h := (hb.hasFDerivAt.restrictScalars ℝ).comp (C.chart i x) hf
  exact DFunLike.congr_fun (ha.hasFDerivAt.fst.unique (h.congr_of_eventuallyEq he)) v

private theorem tangent_self (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (v : B × V) : C.tangent i i x v = v := by
  have he : C.move i i =ᶠ[𝓝 (C.chart i x)] id :=
    (C.around i x hi).mono fun _ h => h.2
  have hd : HasFDerivAt (C.move i i) (ContinuousLinearMap.id ℝ (B × V)) (C.chart i x) :=
    (ContinuousLinearMap.id ℝ (B × V)).hasFDerivAt.congr_of_eventuallyEq he
  exact DFunLike.congr_fun hd.fderiv v

private theorem tangent_chain (i j k : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (hk : x ∈ (C.chart k).source) (v : B × V) :
    C.tangent j k x (C.tangent i j x v) = C.tangent i k x v := by
  have he : C.move i k =ᶠ[𝓝 (C.chart i x)] (C.move j k ∘ C.move i j) := by
    filter_upwards [C.near i j x hi hj] with p hp
    change C.chart k ((C.chart i).symm p) =
      C.chart k ((C.chart j).symm (C.chart j ((C.chart i).symm p)))
    rw [(C.chart j).left_inv hp]
  have hd : HasFDerivAt (C.move j k) (C.tangent j k x) (C.move i j (C.chart i x)) := by
    rw [C.move_at i j x hi]
    exact ((C.move_smooth j k x hj hk).differentiableAt (by simp)).hasFDerivAt
  have h := (hd.comp (C.chart i x)
    ((C.move_smooth i j x hi hj).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he
  exact (DFunLike.congr_fun h.fderiv v).symm

private theorem base_self (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (b : Conj B) : C.baseD i i x b = b := by
  have h := C.first_tangent i i x hi hi (ofConj b, 0)
  rw [C.tangent_self i x hi] at h
  exact h.symm

private theorem base_chain (i j k : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (hk : x ∈ (C.chart k).source) (b : Conj B) :
    C.baseD j k x (C.baseD i j x b) = C.baseD i k x b := by
  have h := congrArg Prod.fst (C.tangent_chain i j k x hi hj hk (ofConj b, 0))
  rw [C.first_tangent j k x hj hk, C.first_tangent i j x hi hj,
    C.first_tangent i k x hi hk] at h
  exact h

private theorem base_push (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (w : CP (B × V)) :
    basePart (push (C.tangent i j x) w) = C.baseD i j x (basePart w) := by
  change (C.tangent i j x w.1).1 - I • (C.tangent i j x w.2).1 =
    C.along i j x (w.1.1 - I • w.2.1)
  rw [C.first_tangent i j x hi hj, C.first_tangent i j x hi hj, map_sub, map_smul]

private theorem tangent_smooth (i j k : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (hk : x ∈ (C.chart k).source) :
    ContDiffAt ℝ ∞ (fun p => C.tangent j k ((C.chart i).symm p)) (C.chart i x) := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ (C.move j k)) (C.move i j (C.chart i x)) := by
    rw [C.move_at i j x hi]
    exact smooth_derivative (C.move_smooth j k x hj hk)
  exact h.comp _ (C.move_smooth i j x hi hj)

private theorem base_smooth (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (b : Conj B) :
    ContDiffAt ℝ ∞ (fun p => ofConj (C.baseD i j ((C.chart i).symm p) b))
      (C.chart i x) := by
  have h := C.tangent_smooth i i j x hi hi hj
  have hv : ContDiffAt ℝ ∞ (fun _ : B × V => (ofConj b, (0 : V))) (C.chart i x) :=
    contDiffAt_const
  refine (h.clm_apply hv).fst.congr_of_eventuallyEq ?_
  filter_upwards [C.around i x hi, C.near i j x hi hj] with p hp hjp
  exact (C.first_tangent i j _ hp.1 hjp (ofConj b, 0)).symm

end Fibration

variable {C : Fibration B V M ι f}

/-- A smooth quotient operator in adapted frames. Compatibility says
that the inverse image of its range is the same distribution in every
chart. Smoothness is expressed in the graph coordinates of that range.
Values outside a chart's domain play no role. -/
structure DOp (C : Fibration B V M ι f) where
  value : ι → X → PointOp B V
  smooth : ∀ i x, x ∈ (C.chart i).source →
    ContDiffAt ℝ ∞ (fun p => normalTest (value i ((C.chart i).symm p))) (C.chart i x)
  compatible : ∀ i j x, x ∈ (C.chart i).source → x ∈ (C.chart j).source →
    ∀ w, normalTest (value i x) w = 0 →
      normalTest (value j x) (push (C.tangent i j x) w) = 0

namespace DOp

variable (D : DOp C)

def proj (i : ι) (p : B × V) : CP (B × V) →L[ℝ] B × V :=
  normalTest (D.value i ((C.chart i).symm p))

private theorem proj_at (i : ι) (x : X) (hi : x ∈ (C.chart i).source) :
    D.proj i (C.chart i x) = normalTest (D.value i x) := by
  unfold proj
  rw [(C.chart i).left_inv hi]

private theorem proj_turn (i : ι) (p : B × V) (w : CP (B × V)) :
    D.proj i p (turn w) = I • D.proj i p w := normal_turn _ _

/-- Germs of smooth sections of the induced antiholomorphic space. -/
abbrev InBar (i : ι) (x : X) (Y : B × V → CP (B × V)) : Prop :=
  ∀ᶠ p in 𝓝 (C.chart i x), ContDiffAt ℝ ∞ Y p ∧ D.proj i p (Y p) = 0

/-- Involutivity of the induced antiholomorphic distribution. -/
def Integrable : Prop :=
  ∀ i x, x ∈ (C.chart i).source → ∀ Y Z, D.InBar i x Y → D.InBar i x Z →
    normalTest (D.value i x) (bracketC Y Z (C.chart i x)) = 0

private theorem member (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (Y : B × V → CP (B × V)) (hY : D.InBar i x Y) :
    normalTest (D.value i x) (Y (C.chart i x)) = 0 := by
  have h := hY.self_of_nhds.2
  rwa [D.proj_at i x hi] at h

private theorem calculate (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (Y Z : B × V → CP (B × V)) (hY : D.InBar i x Y) (hZ : D.InBar i x Z) :
    normalTest (D.value i x) (bracketC Y Z (C.chart i x)) =
      levi (D.proj i) (C.chart i x) (Y (C.chart i x)) (Z (C.chart i x)) := by
  have h := projected_bracket (P := D.proj i) (Y := Y) (Z := Z) (p := C.chart i x)
    ((D.smooth i x hi).differentiableAt (by simp)) (D.proj_turn i _)
    (hY.self_of_nhds.1.differentiableAt (by simp))
    (hZ.self_of_nhds.1.differentiableAt (by simp))
    (hY.mono fun _ h => h.2) (hZ.mono fun _ h => h.2)
  rwa [D.proj_at i x hi] at h

end DOp

/-- The kernel of the original quotient is the conjugate vertical tangent. -/
abbrev VerticalAt (C : Fibration B V M ι f) (i : ι) (x : X)
    (Y : B × V → CP (B × V)) : Prop :=
  ∀ᶠ p in 𝓝 (C.chart i x), ContDiffAt ℝ ∞ Y p ∧ fiberQuot (Y p) = 0

/-- A smooth complex-linear lifting with the quotient equation and the
tangent and conjugate-base change-of-frame laws. -/
structure SmoothLift (D : DOp C) where
  value : ι → X → Conj B → CP (B × V)
  add : ∀ i x, x ∈ (C.chart i).source → ∀ a b,
    value i x (a + b) = value i x a + value i x b
  scale : ∀ i x, x ∈ (C.chart i).source → ∀ (c : ℂ) b,
    value i x (c • b) = scaleC c (value i x b)
  lifts : ∀ i x, x ∈ (C.chart i).source → ∀ b,
    fiberQuot (value i x b) = (D.value i x).val b
  coherent : ∀ i j x, x ∈ (C.chart i).source → x ∈ (C.chart j).source → ∀ b,
    push (C.tangent i j x) (value i x b) = value j x (C.baseD i j x b)
  smooth : ∀ i x, x ∈ (C.chart i).source → ∀ b,
    ContDiffAt ℝ ∞ (fun p => value i ((C.chart i).symm p) b) (C.chart i x)

namespace SmoothLift

variable {D : DOp C} (L : SmoothLift D)

def fieldIn (i : ι) (b : Conj B) (p : B × V) : CP (B × V) :=
  L.value i ((C.chart i).symm p) b

private theorem field_at (i : ι) (x : X) (hi : x ∈ (C.chart i).source) (b : Conj B) :
    L.fieldIn i b (C.chart i x) = L.value i x b := by
  unfold fieldIn
  rw [(C.chart i).left_inv hi]

private theorem belongs (i : ι) (x : X) (hi : x ∈ (C.chart i).source) (b : Conj B) :
    normalTest (D.value i x) (L.value i x b) = 0 :=
  ((lift_iff _ _ _).mp (L.lifts i x hi b)).1

private theorem projects (i : ι) (x : X) (hi : x ∈ (C.chart i).source) (b : Conj B) :
    basePart (L.value i x b) = b := ((lift_iff _ _ _).mp (L.lifts i x hi b)).2

private theorem smooth_near (i : ι) (x : X) (hi : x ∈ (C.chart i).source) (b : Conj B) :
    ∀ᶠ p in 𝓝 (C.chart i x), ContDiffAt ℝ ∞ (L.fieldIn i b) p := by
  filter_upwards [C.around i x hi] with p hp
  have h : ContDiffAt ℝ ∞ (L.fieldIn i b) (C.chart i ((C.chart i).symm p)) :=
    L.smooth i _ hp.1 b
  rwa [hp.2] at h

abbrev HorizontalAt (i : ι) (x : X) (Y : B × V → CP (B × V)) : Prop :=
  ∀ᶠ p in 𝓝 (C.chart i x), ContDiffAt ℝ ∞ Y p ∧ ∃ b, L.fieldIn i b p = Y p

/-- The bracket inclusion in eq:lift_cond for every local pair of sections. -/
def Mixed : Prop :=
  ∀ i x, x ∈ (C.chart i).source → ∀ Y Z,
    VerticalAt C i x Y → L.HorizontalAt i x Z →
    normalTest (D.value i x) (bracketC Y Z (C.chart i x)) = 0

private theorem horizontal (i : ι) (x : X) (hi : x ∈ (C.chart i).source) (b : Conj B) :
    L.HorizontalAt i x (L.fieldIn i b) :=
  (L.smooth_near i x hi b).mono fun _ h => ⟨h, b, rfl⟩

private theorem horizontal_bar (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (Y : B × V → CP (B × V)) (h : L.HorizontalAt i x Y) : D.InBar i x Y := by
  filter_upwards [h, C.around i x hi] with p hp ha
  obtain ⟨b, hb⟩ := hp.2
  refine ⟨hp.1, ?_⟩
  rw [← hb]
  exact L.belongs i _ ha.1 b

private theorem field_bar (i : ι) (x : X) (hi : x ∈ (C.chart i).source) (b : Conj B) :
    D.InBar i x (L.fieldIn i b) :=
  L.horizontal_bar i x hi _ (L.horizontal i x hi b)

end SmoothLift

namespace DOp

variable (D : DOp C)

def LiftingCondition : Prop := ∃ L : SmoothLift D, L.Mixed

private theorem vertical_bar (i : ι) (x : X) (Y : B × V → CP (B × V))
    (h : VerticalAt C i x Y) : D.InBar i x Y := by
  filter_upwards [h] with p hp
  let d := D.value i ((C.chart i).symm p)
  exact ⟨hp.1, ((lift_iff d (Y p) 0).mp (hp.2.trans (map_zero d.val).symm)).1⟩

private theorem proj_other (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) :
    ContDiffAt ℝ ∞ (fun p => normalTest (D.value j ((C.chart i).symm p))) (C.chart i x) := by
  have h : ContDiffAt ℝ ∞ (D.proj j) (C.move i j (C.chart i x)) := by
    rw [C.move_at i j x hi]
    exact D.smooth j x hj
  refine (h.comp _ (C.move_smooth i j x hi hj)).congr_of_eventuallyEq ?_
  filter_upwards [C.near i j x hi hj] with p hp
  change normalTest (D.value j ((C.chart i).symm p)) =
    normalTest (D.value j ((C.chart j).symm (C.chart j ((C.chart i).symm p))))
  rw [(C.chart j).left_inv hp]

/-- Express the splitting chosen in chart j in the frame of chart i. -/
private def choice (i j : ι) (x : X) (b : Conj B) : CP (B × V) :=
  push (C.tangent j i x) (graphLift (D.value j x) (C.baseD i j x b))

private theorem choice_add (i j : ι) (x : X) (a b : Conj B) :
    D.choice i j x (a + b) = D.choice i j x a + D.choice i j x b := by
  unfold choice
  rw [map_add, graph_add, map_add]

private theorem choice_scale (i j : ι) (x : X) (c : ℂ) (b : Conj B) :
    D.choice i j x (c • b) = scaleC c (D.choice i j x b) := by
  unfold choice
  rw [map_smul, graph_scale, push_scale]

private theorem choice_lifts (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (b : Conj B) :
    fiberQuot (D.choice i j x b) = (D.value i x).val b := by
  have h := (lift_iff _ _ _).mp (graph_quot (D.value j x) (C.baseD i j x b))
  rw [lift_iff]
  unfold choice
  refine ⟨D.compatible j i x hj hi _ h.1, ?_⟩
  rw [C.base_push j i x hj hi, h.2, C.base_chain i j i x hi hj hi, C.base_self i x hi]

private theorem choice_move (i k j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hk : x ∈ (C.chart k).source) (hj : x ∈ (C.chart j).source) (b : Conj B) :
    push (C.tangent i k x) (D.choice i j x b) =
      D.choice k j x (C.baseD i k x b) := by
  unfold choice
  rw [C.base_chain i k j x hi hk hj]
  let w := graphLift (D.value j x) (C.baseD i j x b)
  exact Prod.ext (C.tangent_chain j i k x hj hi hk w.1)
    (C.tangent_chain j i k x hj hi hk w.2)

private theorem choice_smooth (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (b : Conj B) :
    ContDiffAt ℝ ∞ (fun p => D.choice i j ((C.chart i).symm p) b) (C.chart i x) := by
  have h := graph_smooth (d := fun p => D.value j ((C.chart i).symm p))
    (b := fun p => C.baseD i j ((C.chart i).symm p) b)
    (D.proj_other i j x hi hj) (C.base_smooth i j x hi hj b)
  have ht := C.tangent_smooth i j i x hi hj hi
  exact (ht.clm_apply h.fst).prodMk (ht.clm_apply h.snd)

end DOp

section Partition

private theorem finite_sum_value {A J : Type*} [AddCommMonoid A]
    (a : J → A) (s : Finset J) (h : ∀ j, j ∉ s → a j = 0) :
    ∑ᶠ j, a j = ∑ j ∈ s, a j := by
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra hn
  exact hj (h j hn)

private theorem smooth_finite_sum {E F J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset J) (a : J → E → F) {p : E}
    (h : ∀ j, ContDiffAt ℝ ∞ (a j) p) :
    ContDiffAt ℝ ∞ (fun q => ∑ j ∈ s, a j q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffAt_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

/-- Extract the smooth weights, their support condition, and a common
finite set of indices on a neighborhood of each point. -/
private theorem Fibration.weights (C : Fibration B V M ι f) :
    ∃ w : ι → X → ℝ,
      (∀ i j x, x ∈ (C.chart i).source →
        ContDiffAt ℝ ∞ (fun p => w j ((C.chart i).symm p)) (C.chart i x)) ∧
      (∀ j x, x ∉ (C.chart j).source → ∀ᶠ y in 𝓝 x, w j y = 0) ∧
      ∀ x, ∃ s : Finset ι, (∑ j ∈ s, w j x) = 1 ∧
        ∀ᶠ y in 𝓝 x, ∀ j, j ∉ s → w j y = 0 := by
  classical
  let U : ι → Set X := fun i => (C.chart i).source
  have ho : ∀ i, IsOpen (U i) := fun i => (C.chart i).open_source
  have hc : (Set.univ : Set X) ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨i, hi⟩ := C.covers x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hp : ∃ r : SmoothPartitionOfUnity ι 𝓘(ℝ, B × V) X Set.univ,
      r.IsSubordinate U := by
    apply SmoothPartitionOfUnity.exists_isSubordinate
    all_goals first | exact isClosed_univ | exact ho | exact hc
  obtain ⟨r, hr⟩ := hp
  refine ⟨fun j x => r j x, ?_, ?_, ?_⟩
  · intro i j x hi
    have h : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, ℝ) ∞ (fun y => r j y)
        ((C.chart i).symm (C.chart i x)) := (r j).contMDiff _
    exact contMDiffAt_iff_contDiffAt.mp
      (h.comp _ (C.fromChart i _ ((C.chart i).map_source hi)))
  · intro j x hx
    have hn : x ∉ closure (Function.support (fun y => r j y)) := fun h => hx (hr j h)
    have he : (closure (Function.support (fun y => r j y)))ᶜ ∈ 𝓝 x :=
      isClosed_closure.isOpen_compl.mem_nhds hn
    filter_upwards [he] with y hy
    by_contra h
    exact hy (subset_closure (show y ∈ Function.support (fun z => r j z) from h))
  · intro x
    have hf : LocallyFinite (fun j => Function.support (fun y => r j y)) := r.locallyFinite
    obtain ⟨s, hs, hfin⟩ := hf x
    let t := hfin.toFinset
    have ht : ∀ᶠ y in 𝓝 x, ∀ j, j ∉ t → r j y = 0 := by
      filter_upwards [hs] with y hy j hj
      by_contra h
      apply hj
      apply hfin.mem_toFinset.mpr
      exact ⟨y, h, hy⟩
    have hsum : ∑ᶠ j, r j x = (1 : ℝ) := r.sum_eq_one (Set.mem_univ x)
    exact ⟨t, (finite_sum_value (fun j => r j x) t ht.self_of_nhds).symm.trans hsum, ht⟩

/-- Smooth splittings exist independently of involutivity. We average
actual local splittings of the quotient equation. -/
private theorem DOp.exists_lift (D : DOp C) : Nonempty (SmoothLift D) := by
  classical
  obtain ⟨w, hw, hzero, hloc⟩ := C.weights
  let l (i : ι) (x : X) (b : Conj B) := ∑ᶠ j, w j x • D.choice i j x b
  have rep (i : ι) (x : X) (s : Finset ι) (hs : ∀ j, j ∉ s → w j x = 0) (b : Conj B) :
      l i x b = ∑ j ∈ s, w j x • D.choice i j x b := by
    apply finite_sum_value
    intro j hj
    rw [hs j hj, zero_smul]
  refine ⟨⟨l, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i x hi a b
    obtain ⟨s, _, h⟩ := hloc x
    rw [rep i x s h.self_of_nhds (a + b), rep i x s h.self_of_nhds a,
      rep i x s h.self_of_nhds b, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [D.choice_add, smul_add]
  · intro i x hi c b
    obtain ⟨s, _, h⟩ := hloc x
    rw [rep i x s h.self_of_nhds (c • b), rep i x s h.self_of_nhds b, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [D.choice_scale, map_smul]
  · intro i x hi b
    obtain ⟨s, hs, h⟩ := hloc x
    rw [rep i x s h.self_of_nhds b, map_sum]
    calc
      _ = ∑ j ∈ s, (w j x : ℂ) • (D.value i x).val b := by
        apply Finset.sum_congr rfl
        intro j _
        rw [fiberQuot_real]
        by_cases hj : x ∈ (C.chart j).source
        · rw [D.choice_lifts i j x hi hj b]
        · rw [(hzero j x hj).self_of_nhds, Complex.ofReal_zero, zero_smul, zero_smul]
      _ = _ := by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]
  · intro i k x hi hk b
    obtain ⟨s, _, h⟩ := hloc x
    rw [rep i x s h.self_of_nhds b, rep k x s h.self_of_nhds (C.baseD i k x b), map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    by_cases hj : x ∈ (C.chart j).source
    · rw [D.choice_move i k j x hi hk hj b]
    · rw [(hzero j x hj).self_of_nhds, zero_smul, zero_smul]
  · intro i x hi b
    obtain ⟨s, _, h⟩ := hloc x
    let a : ι → B × V → CP (B × V) := fun j p =>
      w j ((C.chart i).symm p) • D.choice i j ((C.chart i).symm p) b
    have ha (j : ι) : ContDiffAt ℝ ∞ (a j) (C.chart i x) := by
      by_cases hj : x ∈ (C.chart j).source
      · exact (hw i j x hi).smul (D.choice_smooth i j x hi hj b)
      · have hc : ContDiffAt ℝ ∞ (fun _ : B × V => (0 : CP (B × V)))
            (C.chart i x) := contDiffAt_const
        refine hc.congr_of_eventuallyEq ?_
        filter_upwards [(C.back i x hi).eventually (hzero j x hj)] with p hp
        dsimp only [a]
        rw [hp, zero_smul]
    refine (smooth_finite_sum s a ha).congr_of_eventuallyEq ?_
    filter_upwards [(C.back i x hi).eventually h] with p hp
    exact rep i _ s hp b

end Partition

/-- Local representatives of a map from the pulled-back exterior square
of the conjugate base tangent to the normal quotient. A chart domain is
indexed by its subtype, so the zero tensor is the pointwise zero map. -/
abbrev CurvatureTensor (D : DOp C) :=
  (i : ι) → (z : {x : X // x ∈ (C.chart i).source}) →
    Square (Conj B) →ₗ[ℂ] Normal (D.value i z.1)

/-- Smooth local representatives on every pair of frame vectors,
together with descent of their quotient classes under the tangent maps.
The condition on every representative makes the descent intrinsic. -/
def SmoothBundleMap (D : DOp C) (F : CurvatureTensor D) : Prop :=
  (∀ i (a b : Conj B), ∃ Y : B × V → CP (B × V),
    ∀ x (hi : x ∈ (C.chart i).source),
      ContDiffAt ℝ ∞ Y (C.chart i x) ∧
      classOf (D.value i x) (Y (C.chart i x)) = F i ⟨x, hi⟩ (wedge a b)) ∧
  ∀ i j x (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source)
    (a b : Conj B) (w : CP (B × V)),
    classOf (D.value i x) w = F i ⟨x, hi⟩ (wedge a b) →
    classOf (D.value j x) (push (C.tangent i j x) w) =
      F j ⟨x, hj⟩ (wedge (C.baseD i j x a) (C.baseD i j x b))

namespace SmoothLift

variable {D : DOp C} (L : SmoothLift D)

def bracketValue (i : ι) (x : X) (a b : Conj B) : CP (B × V) :=
  bracketC (L.fieldIn i a) (L.fieldIn i b) (C.chart i x)

/-- The bracket formula of Lemma 2.7 on decomposable bivectors. -/
def Formula (F : CurvatureTensor D) : Prop :=
  ∀ i x (hi : x ∈ (C.chart i).source) (a b : Conj B),
    F i ⟨x, hi⟩ (wedge a b) = classOf (D.value i x) (L.bracketValue i x a b)

def coefficient (i : ι) (x : X) (a b : Conj B) : B × V :=
  levi (D.proj i) (C.chart i x) (L.value i x a) (L.value i x b)

private theorem coefficient_add (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (a b t : Conj B) : L.coefficient i x (a + b) t =
      L.coefficient i x a t + L.coefficient i x b t := by
  unfold coefficient
  rw [L.add i x hi, levi_add]

private theorem coefficient_scale (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (c : ℂ) (a t : Conj B) : L.coefficient i x (c • a) t = c • L.coefficient i x a t := by
  unfold coefficient
  rw [L.scale i x hi]
  exact levi_scale (P := D.proj i) ((D.smooth i x hi).differentiableAt (by simp))
    (D.proj_turn i) c _ _

/-- The alternating horizontal bracket followed by the normal quotient. -/
def curvature : CurvatureTensor D := fun i z =>
  (normalClass (D.value i z.1)).comp
    (descendSquare (L.coefficient i z.1) (L.coefficient_add i z.1 z.2)
      (L.coefficient_scale i z.1 z.2) (fun _ => sub_self _)
      (fun _ _ => levi_skew _ _ _ _))

private theorem evaluate (i : ι) (x : X) (hi : x ∈ (C.chart i).source) (a b : Conj B) :
    L.curvature i ⟨x, hi⟩ (wedge a b) =
      normalClass (D.value i x) (L.coefficient i x a b) := rfl

private theorem bracket_coefficient (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (a b : Conj B) :
    normalTest (D.value i x) (L.bracketValue i x a b) = L.coefficient i x a b := by
  have h := D.calculate i x hi _ _ (L.field_bar i x hi a) (L.field_bar i x hi b)
  rw [L.field_at i x hi a, L.field_at i x hi b] at h
  exact h

private theorem own_formula : L.Formula L.curvature := by
  intro i x hi a b
  rw [L.evaluate i x hi a b, class_projection, L.bracket_coefficient i x hi]

private theorem change_coefficient (i j : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (a b : Conj B) :
    normalTest (D.value j x) (push (C.tangent i j x) (L.bracketValue i x a b)) =
      L.coefficient j x (C.baseD i j x a) (C.baseD i j x b) := by
  have hm (t : Conj B) : ∀ᶠ p in 𝓝 (C.chart i x),
      D.proj j (C.move i j p) (pushed (C.move i j) (L.fieldIn i t) p) = 0 := by
    filter_upwards [C.around i x hi, C.near i j x hi hj] with p hp hjp
    have h := D.compatible i j _ hp.1 hjp _ (L.belongs i _ hp.1 t)
    unfold Fibration.tangent at h
    rw [hp.2] at h
    change normalTest (D.value j ((C.chart j).symm (C.chart j ((C.chart i).symm p))))
      (push (fderiv ℝ (C.move i j) p) (L.value i ((C.chart i).symm p) t)) = 0
    rw [(C.chart j).left_inv hjp]
    exact h
  have hd : DifferentiableAt ℝ (D.proj j) (C.move i j (C.chart i x)) := by
    rw [C.move_at i j x hi]
    exact (D.smooth j x hj).differentiableAt (by simp)
  have e := projected_change (g := C.move i j) (P := D.proj j)
    (p := C.chart i x) (Y := L.fieldIn i a) (Z := L.fieldIn i b)
    (C.move_smooth i j x hi hj) hd (D.proj_turn j _)
    ((L.smooth i x hi a).differentiableAt (by simp))
    ((L.smooth i x hi b).differentiableAt (by simp)) (hm a) (hm b)
  rw [C.move_at i j x hi, D.proj_at j x hj, L.field_at i x hi a, L.field_at i x hi b] at e
  change normalTest (D.value j x) (push (C.tangent i j x) (L.bracketValue i x a b)) =
    levi (D.proj j) (C.chart j x) (push (C.tangent i j x) (L.value i x a))
      (push (C.tangent i j x) (L.value i x b)) at e
  rw [L.coherent i j x hi hj a, L.coherent i j x hi hj b] at e
  exact e

private theorem smooth_curvature : SmoothBundleMap D L.curvature := by
  constructor
  · intro i a b
    refine ⟨bracketC (L.fieldIn i a) (L.fieldIn i b), ?_⟩
    intro x hi
    exact ⟨smooth_bracket (L.smooth_near i x hi a) (L.smooth_near i x hi b),
      (L.own_formula i x hi a b).symm⟩
  · intro i j x hi hj a b w hw
    rw [L.own_formula i x hi a b] at hw
    have h := (class_eq _ _ _).mp hw
    have e := D.compatible i j x hi hj (w - L.bracketValue i x a b)
      (by rw [map_sub, h, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at e
    rw [class_projection, e, L.change_coefficient i j x hi hj,
      L.evaluate j x hj (C.baseD i j x a) (C.baseD i j x b)]

end SmoothLift

private theorem vertical_constant (C : Fibration B V M ι f) (i : ι) (x : X)
    (v : CP (B × V)) (hv : fiberQuot v = 0) :
    VerticalAt C i x (fun _ => v) :=
  Eventually.of_forall fun _ => ⟨contDiffAt_const, hv⟩

/-- In adapted fiber coordinates the conjugate vertical frame has
zero bracket. Tensoriality then supplies the vertical-vertical term. -/
private theorem DOp.vertical_vertical (D : DOp C) (i : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (v w : CP (B × V))
    (hv : fiberQuot v = 0) (hw : fiberQuot w = 0) :
    levi (D.proj i) (C.chart i x) v w = 0 := by
  have hy := D.vertical_bar i x _ (vertical_constant C i x v hv)
  have hz := D.vertical_bar i x _ (vertical_constant C i x w hw)
  have e := D.calculate i x hi _ _ hy hz
  refine e.symm.trans ?_
  rw [bracket_formula (hy.self_of_nhds.1.differentiableAt (by simp))
    (hz.self_of_nhds.1.differentiableAt (by simp))]
  simp [diffC]

namespace SmoothLift

variable {D : DOp C} (L : SmoothLift D)

/-- The vertical summand in the splitting of the short exact sequence. -/
private theorem remainder (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (u : CP (B × V)) (hu : normalTest (D.value i x) u = 0) :
    fiberQuot (u - L.value i x (basePart u)) = 0 := by
  rw [map_sub, L.lifts i x hi, sub_eq_zero]
  exact (lift_iff _ _ _).mpr ⟨hu, rfl⟩

private theorem vertical_horizontal (m : L.Mixed) (i : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (v : CP (B × V)) (hv : fiberQuot v = 0)
    (b : Conj B) : levi (D.proj i) (C.chart i x) v (L.value i x b) = 0 := by
  have hy := vertical_constant C i x v hv
  have hz := L.horizontal i x hi b
  have e := D.calculate i x hi _ _ (D.vertical_bar i x _ hy) (L.field_bar i x hi b)
  rw [L.field_at i x hi b] at e
  exact e.symm.trans (m i x hi _ _ hy hz)

/-- The mixed condition and vertical involutivity annihilate the whole
vertical summand against every antiholomorphic vector. -/
private theorem radical (m : L.Mixed) (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
    (v w : CP (B × V)) (hv : fiberQuot v = 0)
    (hw : normalTest (D.value i x) w = 0) :
    levi (D.proj i) (C.chart i x) v w = 0 := by
  have r := L.remainder i x hi w hw
  have e := levi_add_right (D.proj i) (C.chart i x) v
    (w - L.value i x (basePart w)) (L.value i x (basePart w))
  rw [sub_add_cancel, D.vertical_vertical i x hi _ _ hv r,
    L.vertical_horizontal m i x hi v hv, zero_add] at e
  exact e

private theorem replace_left (m : L.Mixed) (i : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (u v : CP (B × V))
    (hu : normalTest (D.value i x) u = 0) (hv : normalTest (D.value i x) v = 0) :
    levi (D.proj i) (C.chart i x) u v =
      levi (D.proj i) (C.chart i x) (L.value i x (basePart u)) v := by
  have e := levi_add (D.proj i) (C.chart i x)
    (u - L.value i x (basePart u)) (L.value i x (basePart u)) v
  rw [sub_add_cancel, L.radical m i x hi _ _ (L.remainder i x hi u hu) hv, zero_add] at e
  exact e

private theorem reduce_horizontal (m : L.Mixed) (i : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (u v : CP (B × V))
    (hu : normalTest (D.value i x) u = 0) (hv : normalTest (D.value i x) v = 0) :
    levi (D.proj i) (C.chart i x) u v = L.coefficient i x (basePart u) (basePart v) := by
  calc
    _ = levi (D.proj i) (C.chart i x) (L.value i x (basePart u)) v :=
      L.replace_left m i x hi u v hu hv
    _ = -levi (D.proj i) (C.chart i x) v (L.value i x (basePart u)) :=
      levi_skew _ _ _ _
    _ = -levi (D.proj i) (C.chart i x) (L.value i x (basePart v))
        (L.value i x (basePart u)) :=
      congrArg Neg.neg (L.replace_left m i x hi v _ hv (L.belongs i x hi _))
    _ = _ := (levi_skew _ _ _ _).symm

private theorem all_mixed (m : L.Mixed) (K : SmoothLift D) : K.Mixed := by
  intro i x hi Y Z hy hz
  have hY := D.vertical_bar i x Y hy
  have hZ := K.horizontal_bar i x hi Z hz
  rw [D.calculate i x hi Y Z hY hZ]
  exact L.radical m i x hi _ _ hy.self_of_nhds.2 (D.member i x hi Z hZ)

private theorem all_formulas (m : L.Mixed) (K : SmoothLift D) : K.Formula L.curvature := by
  intro i x hi a b
  have e := L.reduce_horizontal m i x hi (K.value i x a) (K.value i x b)
    (K.belongs i x hi a) (K.belongs i x hi b)
  rw [K.projects i x hi a, K.projects i x hi b] at e
  rw [L.evaluate i x hi a b, class_projection, K.bracket_coefficient i x hi]
  exact congrArg (normalClass (D.value i x)) e.symm

private theorem zero_iff (m : L.Mixed) : L.curvature = 0 ↔ D.Integrable := by
  constructor
  · intro h i x hi Y Z hY hZ
    have hk (a b : Conj B) : L.coefficient i x a b = 0 := by
      apply (normalClass_zero (D.value i x) _).mp
      have he := congrArg (fun F : CurvatureTensor D => F i ⟨x, hi⟩ (wedge a b)) h
      change L.curvature i ⟨x, hi⟩ (wedge a b) = 0 at he
      exact (L.evaluate i x hi a b).symm.trans he
    rw [D.calculate i x hi Y Z hY hZ,
      L.reduce_horizontal m i x hi _ _ (D.member i x hi Y hY) (D.member i x hi Z hZ)]
    exact hk _ _
  · intro h
    funext i z
    obtain ⟨x, hi⟩ := z
    change L.curvature i ⟨x, hi⟩ = 0
    apply square_zero
    intro a b
    rw [L.own_formula i x hi a b]
    exact (class_zero _ _).mpr
      (h i x hi _ _ (L.field_bar i x hi a) (L.field_bar i x hi b))

end SmoothLift

/-- Lemma 2.7. The curvature is a smooth bundle map on the exterior
square. Its value on a ∧ b is the class of the bracket of the lifted
fields. The construction and the mixed bracket condition are independent
of the splitting. Integrability gives the lifting condition without
requiring a splitting as input. -/
theorem dolbeault_curvature_criterion (D : DOp C) :
    (D.LiftingCondition → ∃ F : CurvatureTensor D,
      SmoothBundleMap D F ∧ (F = 0 ↔ D.Integrable) ∧
      ∀ L : SmoothLift D, L.Mixed ∧ L.Formula F) ∧
    (D.Integrable → D.LiftingCondition) := by
  constructor
  · rintro ⟨L, m⟩
    exact ⟨L.curvature, L.smooth_curvature, L.zero_iff m,
      fun K => ⟨L.all_mixed m K, L.all_formulas m K⟩⟩
  · intro h
    obtain ⟨L⟩ := D.exists_lift
    refine ⟨L, ?_⟩
    intro i x hi Y Z hy hz
    exact h i x hi Y Z (D.vertical_bar i x Y hy) (L.horizontal_bar i x hi Z hz)

end NzLean.Foundations.Lemma27

end
