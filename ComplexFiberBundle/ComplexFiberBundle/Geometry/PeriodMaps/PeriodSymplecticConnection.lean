import ComplexFiberBundle.Geometry.PeriodMaps.PeriodSymplectic
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodPotential
import ComplexFiberBundle.Geometry.Twisting.RealLiftCorrection
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv:2602.13838v3, Proposition 6.20, source line 2532.

X and Y are the real and imaginary parts of the period matrix. We use
representatives of the cotangent coordinates on the covering chart.
The vertical correction is measured from the lift keeping the de Rham
periods fixed. Its horizontal equations and solution come from
PaperGeometry.PeriodSymplectic. The change of representatives is included
explicitly, allowing arbitrary real translations of the real periods.

The complexification and real-part conventions are those of Lemma 6.1.
The uniqueness argument compares the four real coefficients on diagonal
period directions and uses continuity along cotangent rays at the zero
section. Smooth coefficients on the quotient pull back to the coefficients
considered here. We also prove the stronger fiberwise continuity version.

The parent application is the twisted Simpson correspondence for abelian
cotangent bundles. The arbitrary curve family and moduli-space comparison
in Theorem 6.32 remain separate.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter
open scoped BigOperators Topology ContDiff
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NzLean.VariationNonabelianHodgeStructure.Lemma61

namespace NzLean.VariationNonabelianHodgeStructure.Proposition620

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Vertical (n : ℕ) := Coordinates (Vec n)
abbrev RealEnd (n : ℕ) := Vec n →L[ℝ] Vec n
abbrev Imaginary (n : ℕ) := Vec n ≃L[ℝ] Vec n
abbrev PeriodChart (n : ℕ) := (RealEnd n × RealEnd n) × Vertical n

variable {n : ℕ}

def coordinate (i : Fin n) : Vec n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

def basisVector (i : Fin n) : Vec n := fun k => if k = i then 1 else 0

def standardPair : Vec n →L[ℝ] Vec n →L[ℝ] ℝ :=
  ∑ i : Fin n, (coordinate i).smulRight (coordinate i)

/-- Symmetric period matrices with positive definite imaginary part. -/
def Siegel (X Y : RealEnd n) : Prop :=
  (∀ u v, standardPair u (X v) = standardPair v (X u)) ∧
  (∀ u v, standardPair u (Y v) = standardPair v (Y u)) ∧
  (∀ u, u ≠ 0 → 0 < standardPair u (Y u))

def chartDomain (n : ℕ) : Set (PeriodChart n) :=
  {z | Siegel z.1.1 z.1.2}

/-- The derivative Vᵢⱼ of a symmetric period matrix in its independent
entry Πᵢⱼ. A diagonal entry occurs only once. -/
def direction (i j : Fin n) : RealEnd n :=
  if i = j then (coordinate i).smulRight (basisVector i)
  else (coordinate j).smulRight (basisVector i) +
    (coordinate i).smulRight (basisVector j)

private theorem direction_diag (i : Fin n) (x : Vec n) :
    direction i i x i = x i := by
  have hd : direction i i = (coordinate i).smulRight (basisVector i) := by
    simp [direction]
  rw [hd]
  change x i * (if i = i then (1 : ℝ) else 0) = x i
  simp

/-- Linear realizations of the two relative complex structures. -/
def JA (Y : Imaginary n) : Vertical n →ₗ[ℝ] Vertical n where
  toFun := structureA Y.toLinearEquiv
  map_add' u v := by simp [structureA, map_add, add_comm]
  map_smul' a v := by simp [structureA, map_smul, smul_neg]

def JB (n : ℕ) : Vertical n →ₗ[ℝ] Vertical n where
  toFun := structureB
  map_add' u v := by simp [structureB, add_comm]
  map_smul' a v := by simp [structureB, smul_neg]

def JC (Y : Imaginary n) : Vertical n →ₗ[ℝ] Vertical n :=
  (JA Y).comp (JB n)

private theorem squareC (Y : Imaginary n) (v : Vertical n) :
    JC Y (JC Y v) = -v := by
  have hb : JB n (JB n v) = -v := structureB_sq v
  have hab : JA Y (JB n (JB n v)) = -(JB n (JA Y (JB n v))) :=
    structures_anticommute Y.toLinearEquiv (structureB v)
  rw [hb, map_neg] at hab
  have he : JB n (JA Y (JB n v)) = JA Y v := (neg_inj.mp hab).symm
  change JA Y (JB n (JA Y (JB n v))) = -v
  rw [he]
  exact structureA_sq Y.toLinearEquiv v

private def weight : ℝ := (Real.sqrt 2)⁻¹

private theorem weight_value : weight = Real.sqrt (1 / 2) := by
  unfold weight
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div]

private theorem weight_sq : weight * weight = (1 : ℝ) / 2 := by
  rw [weight_value, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem normalize (v : Vertical n) :
    weight • (weight • ((2 : ℝ) • v)) = v := by
  rw [smul_smul, weight_sq, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

/-- The inverse real twist, with inverse given by (id + J_C)/√2. -/
def betaRealInv (Y : Imaginary n) : Vertical n ≃ₗ[ℝ] Vertical n where
  toFun := inversePeriodTwist Y
  invFun v := weight • (v + JC Y v)
  map_add' u v := by
    change weight • (u + v - JC Y (u + v)) =
      weight • (u - JC Y u) + weight • (v - JC Y v)
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' a v := by
    change weight • (a • v - JC Y (a • v)) = a • (weight • (v - JC Y v))
    rw [map_smul, ← smul_sub, smul_comm]
  left_inv v := by
    change weight • (weight • (v - JC Y v) + JC Y (weight • (v - JC Y v))) = v
    rw [map_smul, map_sub, squareC, ← smul_add]
    have he : v - JC Y v + (JC Y v - -v) = (2 : ℝ) • v := by
      rw [two_smul]
      abel
    rw [he, normalize]
  right_inv v := by
    change weight • (weight • (v + JC Y v) - JC Y (weight • (v + JC Y v))) = v
    rw [map_smul, map_add, squareC, ← smul_sub]
    have he : v + JC Y v - (JC Y v + -v) = (2 : ℝ) • v := by
      rw [two_smul]
      abel
    rw [he, normalize]

private theorem intertwines (Y : Imaginary n) (v : Vertical n) :
    betaRealInv Y (JB n v) = JA Y (betaRealInv Y v) := by
  have hb : JB n (JB n v) = -v := structureB_sq v
  have ha : JA Y (JA Y (JB n v)) = -(JB n v) :=
    structureA_sq Y.toLinearEquiv (JB n v)
  change weight • (JB n v - JA Y (JB n (JB n v))) =
    JA Y (weight • (v - JA Y (JB n v)))
  rw [hb, map_neg, map_smul, map_sub, ha, sub_neg_eq_add, sub_neg_eq_add, add_comm]

/-- The common real metric computed from the relative Kähler form. -/
def hodgeMetric (Y : Imaginary n) (u v : Vertical n) : ℝ :=
  fiberOmegaA standardPair u (structureA Y.toLinearEquiv v)

private theorem metric_formula (Y : Imaginary n)
    (hs : ∀ x y, standardPair x (Y y) = standardPair y (Y x))
    (u v : Vertical n) :
    hodgeMetric Y u v =
      (standardPair (Y.symm u.1.1) (Y (Y.symm v.1.1)) +
        standardPair u.2.1 (Y v.2.1)) +
      (standardPair u.2.2 (Y v.2.2) +
        standardPair (Y.symm u.1.2) (Y (Y.symm v.1.2))) := by
  change standardPair u.2.1 (Y v.2.1) - standardPair (-Y.symm v.1.2) u.1.2 +
    standardPair u.2.2 (Y v.2.2) - standardPair (-Y.symm v.1.1) u.1.1 = _
  rw [hs (Y.symm u.1.1) (Y.symm v.1.1), hs (Y.symm u.1.2) (Y.symm v.1.2)]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_neg,
    ContinuousLinearMap.neg_apply]
  ring

private theorem rotate_block (Y : Imaginary n) (x y a b : Vec n) :
    standardPair (weight • (x - y)) (Y (weight • (a - b))) +
      standardPair (weight • (y + x)) (Y (weight • (b + a))) =
    standardPair x (Y a) + standardPair y (Y b) := by
  calc
    _ = (weight * weight) *
        (2 * (standardPair x (Y a) + standardPair y (Y b))) := by
      simp only [map_smul, map_sub, map_add, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [weight_sq]
      ring

private theorem inverse_isometry (Y : Imaginary n)
    (hs : ∀ x y, standardPair x (Y y) = standardPair y (Y x))
    (u v : Vertical n) :
    hodgeMetric Y (betaRealInv Y u) (betaRealInv Y v) = hodgeMetric Y u v := by
  have qx (z : Vertical n) : Y.symm (betaRealInv Y z).1.1 =
      weight • (Y.symm z.1.1 - z.2.1) := by
    change Y.symm (weight • (z.1.1 - Y z.2.1)) = _
    rw [map_smul, map_sub, ContinuousLinearEquiv.symm_apply_apply]
  have qy (z : Vertical n) : Y.symm (betaRealInv Y z).1.2 =
      weight • (Y.symm z.1.2 + z.2.2) := by
    change Y.symm (weight • (z.1.2 - Y (-z.2.2))) = _
    rw [map_smul, map_sub, ContinuousLinearEquiv.symm_apply_apply, sub_neg_eq_add]
  have px (z : Vertical n) : (betaRealInv Y z).2.1 =
      weight • (z.2.1 + Y.symm z.1.1) := by
    change weight • (z.2.1 - -Y.symm z.1.1) = _
    rw [sub_neg_eq_add]
  have py (z : Vertical n) : (betaRealInv Y z).2.2 =
      weight • (z.2.2 - Y.symm z.1.2) := by
    change weight • (z.2.2 - -Y.symm (-z.1.2)) = _
    rw [map_neg, neg_neg]
  rw [metric_formula Y hs, metric_formula Y hs]
  simp only [qx, qy, px, py, rotate_block]

/-- Projection of a real tangent vector to its (1,0) part. -/
def part10 (J : Vertical n →ₗ[ℝ] Vertical n) (v : Vertical n) :
    Complexified (Vertical n) :=
  parts ((2 : ℝ)⁻¹ • v) ((-(2 : ℝ)⁻¹) • J v)

private theorem part10_real (J : Vertical n →ₗ[ℝ] Vertical n) (v : Vertical n) :
    realIn v = part10 J v + bar (part10 J v) := by
  have h := real_sum (part10 J v)
  have e : realPart (part10 J v) + realPart (part10 J v) = v := by
    change (2 : ℝ)⁻¹ • v + (2 : ℝ)⁻¹ • v = v
    rw [← add_smul, show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]
  rw [e] at h
  exact h

private theorem part10_eigen (J : Vertical n →ₗ[ℝ] Vertical n)
    (hJ : ∀ v, J (J v) = -v) (v : Vertical n) :
    complexify J (part10 J v) = Complex.I • part10 J v := by
  apply complexified_ext
  · change J ((2 : ℝ)⁻¹ • v) = Complex.I.re • ((2 : ℝ)⁻¹ • v) -
      Complex.I.im • ((-(2 : ℝ)⁻¹) • J v)
    simp [map_smul, neg_smul]
  · change J ((-(2 : ℝ)⁻¹) • J v) = Complex.I.re • ((-(2 : ℝ)⁻¹) • J v) +
      Complex.I.im • ((2 : ℝ)⁻¹ • v)
    rw [map_smul, hJ]
    simp [neg_smul, smul_neg]

private theorem part10_scale (J : Vertical n →ₗ[ℝ] Vertical n)
    (a : ℝ) (v : Vertical n) :
    part10 J (a • v) = (a : ℂ) • part10 J v := by
  apply complexified_ext
  · change (2 : ℝ)⁻¹ • (a • v) =
      (a : ℂ).re • ((2 : ℝ)⁻¹ • v) - (a : ℂ).im • ((-(2 : ℝ)⁻¹) • J v)
    rw [Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, smul_comm]
  · change (-(2 : ℝ)⁻¹) • J (a • v) =
      (a : ℂ).re • ((-(2 : ℝ)⁻¹) • J v) + (a : ℂ).im • ((2 : ℝ)⁻¹ • v)
    rw [map_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, smul_comm]

/-- Ambient complexification of the inverse real isometry. Its restriction
between the positive eigenspaces is the inverse β of Lemma 6.1. -/
def betaComplexInv (Y : Imaginary n) :
    Complexified (Vertical n) ≃ₗ[ℂ] Complexified (Vertical n) where
  toFun z := complexify (betaRealInv Y).toLinearMap z
  invFun z := complexify (betaRealInv Y).symm.toLinearMap z
  left_inv z := by
    apply complexified_ext
    · exact (betaRealInv Y).symm_apply_apply (realPart z)
    · exact (betaRealInv Y).symm_apply_apply (imagPart z)
  right_inv z := by
    apply complexified_ext
    · exact (betaRealInv Y).apply_symm_apply (realPart z)
    · exact (betaRealInv Y).apply_symm_apply (imagPart z)
  map_add' z w := by
    apply complexified_ext
    · exact map_add (betaRealInv Y) (realPart z) (realPart w)
    · exact map_add (betaRealInv Y) (imagPart z) (imagPart w)
  map_smul' a z := by
    apply complexified_ext
    · change betaRealInv Y (a.re • realPart z - a.im • imagPart z) =
        a.re • betaRealInv Y (realPart z) - a.im • betaRealInv Y (imagPart z)
      rw [map_sub, map_smul, map_smul]
    · change betaRealInv Y (a.re • imagPart z + a.im • realPart z) =
        a.re • betaRealInv Y (imagPart z) + a.im • betaRealInv Y (realPart z)
      rw [map_add, map_smul, map_smul]

private theorem eigen_iff (Y : Imaginary n) (z : Complexified (Vertical n)) :
    complexify (JB n) z = Complex.I • z ↔
      complexify (JA Y) (betaComplexInv Y z) = Complex.I • betaComplexInv Y z := by
  have he : complexify (JA Y) (betaComplexInv Y z) =
      betaComplexInv Y (complexify (JB n) z) := by
    apply complexified_ext
    · exact (intertwines Y (realPart z)).symm
    · exact (intertwines Y (imagPart z)).symm
  rw [he, ← map_smul (betaComplexInv Y) Complex.I z]
  exact ⟨fun h => congrArg (betaComplexInv Y) h, fun h => (betaComplexInv Y).injective h⟩

private theorem real_correspondence (Y : Imaginary n) (v : Vertical n)
    (z : Complexified (Vertical n)) (h : realIn v = z + bar z) :
    realIn (betaRealInv Y v) = betaComplexInv Y z + bar (betaComplexInv Y z) := by
  have he := congrArg realPart h
  change v = realPart z + realPart z at he
  rw [he, map_add]
  exact real_sum (betaComplexInv Y z)

private theorem forward_correspondence (Y : Imaginary n) (v : Vertical n)
    (z : Complexified (Vertical n)) (h : realIn v = z + bar z) :
    realIn ((betaRealInv Y).symm v) =
      (betaComplexInv Y).symm z + bar ((betaComplexInv Y).symm z) := by
  have he := congrArg realPart h
  change v = realPart z + realPart z at he
  rw [he, map_add]
  exact real_sum ((betaComplexInv Y).symm z)

private theorem complex_part10 (Y : Imaginary n) (v : Vertical n) :
    betaComplexInv Y (part10 (JB n) v) = part10 (JA Y) (betaRealInv Y v) := by
  apply complexified_ext
  · exact map_smul (betaRealInv Y) ((2 : ℝ)⁻¹) v
  · change betaRealInv Y ((-(2 : ℝ)⁻¹) • JB n v) =
      (-(2 : ℝ)⁻¹) • JA Y (betaRealInv Y v)
    rw [map_smul, intertwines]

/-- Coefficients in the order ((q,q̄),(p,p̄)), evaluated on a real
coordinate functional and extended complex-linearly to tangent vectors. -/
def readQP (l : Vec n →ₗ[ℝ] ℝ) (z : Complexified (Vertical n)) :
    (ℂ × ℂ) × (ℂ × ℂ) :=
  ((component l (realPart z).1 + Complex.I * component l (imagPart z).1,
    star (component l (realPart z).1) + Complex.I * star (component l (imagPart z).1)),
   (component l (realPart z).2 + Complex.I * component l (imagPart z).2,
    star (component l (realPart z).2) + Complex.I * star (component l (imagPart z).2)))

/-- The vertical difference of the symplectic and flat lifts. -/
def correction (X : RealEnd n) (Y : Imaginary n) (V : RealEnd n)
    (p : Vec n × Vec n) : Vertical n :=
  ofPeriod Y.toLinearEquiv X.toLinearMap (symplecticPeriodCorrection X V Y p)

private theorem lift_equations (X : RealEnd n) (Y : Imaginary n) (V : RealEnd n)
    (p : Vec n × Vec n) :
    ∀ γ, SolvesSymplecticLift X V Y (-p.1) (X p.1 - Y p.2) γ ↔
      γ = symplecticPeriodCorrection X V Y p := by
  have hp : (-(-p.1), -Y.symm (X p.1 - Y p.2 + X (-p.1))) = p := by
    apply Prod.ext
    · exact neg_neg p.1
    · change -Y.symm (X p.1 - Y p.2 + X (-p.1)) = p.2
      rw [map_neg, show X p.1 - Y p.2 + -(X p.1) = -(Y p.2) by abel,
        map_neg, ContinuousLinearEquiv.symm_apply_apply, neg_neg]
  have h := symplecticPeriodCorrection_unique X V Y (-p.1) (X p.1 - Y p.2)
  dsimp only at h
  rw [hp] at h
  exact h

private theorem read_correction (X : RealEnd n) (Y : Imaginary n) (V : RealEnd n)
    (p : Vec n × Vec n) (l : Vec n →ₗ[ℝ] ℝ) :
    readQP l (part10 (JA Y) (correction X Y V p)) =
      ((Complex.I * component l (V p.1, V p.2), 0),
       (0, Complex.I * component l (Y.symm (V p.1), Y.symm (V p.2)))) := by
  unfold correction
  rw [ofPeriod_symplecticCorrection]
  have ha : JA Y ((-V p.2, V p.1), (-Y.symm (V p.2), -Y.symm (V p.1))) =
      ((-V p.1, -V p.2), (-Y.symm (V p.1), Y.symm (V p.2))) := by
    change ((Y (-Y.symm (V p.1)), Y (-Y.symm (V p.2))),
      (-Y.symm (V p.1), -Y.symm (-V p.2))) = _
    simp
  unfold part10
  rw [ha]
  apply Prod.ext <;> apply Prod.ext <;> apply Complex.ext <;>
    simp [readQP, component, Prod.smul_mk, smul_eq_mul] <;> ring

private theorem read_higgs (V : RealEnd n) (p : Vec n × Vec n)
    (l : Vec n →ₗ[ℝ] ℝ) :
    readQP l (part10 (JB n) (realHiggs V p)) =
      ((-(Complex.I / 2) * component l (V p.1, V p.2), 0), (0, 0)) := by
  rw [← component_realHiggs V p l]
  have hb : JB n (realHiggs V p) = structureB (realHiggs V p) := rfl
  unfold part10
  rw [hb]
  apply Prod.ext <;> apply Prod.ext <;> apply Complex.ext <;>
    simp [readQP, structureB, realHiggs, component,
      Prod.smul_mk, smul_eq_mul] <;> ring

private theorem complex_reconstruction (X : RealEnd n) (Y : Imaginary n)
    (V : RealEnd n) (p : Vec n × Vec n) :
    part10 (JA Y) (-correction X Y V p) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) • betaComplexInv Y (part10 (JB n) (realHiggs V p)) := by
  have he : -correction X Y V p =
      (2 * Real.sqrt 2) • betaRealInv Y (realHiggs V p) :=
    periodTwist_reconstruction X V Y p
  rw [he, part10_scale, complex_part10]

/-- The quaternionic endomorphism in the uniqueness assertion. -/
def quaternion (Y : Imaginary n) (a b c d : ℝ) : Vertical n →ₗ[ℝ] Vertical n :=
  a • (LinearMap.id : Vertical n →ₗ[ℝ] Vertical n) + b • JA Y + c • JB n + d • JC Y

private theorem canonical_quaternion (Y : Imaginary n) (v : Vertical n) :
    quaternion Y weight 0 0 (-weight) v = inversePeriodTwist Y v := by
  change weight • v + (0 : ℝ) • JA Y v + (0 : ℝ) • JB n v +
    (-weight) • JC Y v = weight • (v - JC Y v)
  simp [sub_eq_add_neg, neg_smul, smul_neg]

/-- The four components of the quaternionic action on a pure q vector. -/
private theorem quaternion_q (Y : Imaginary n) (a b c d : ℝ) (x y : Vec n) :
    quaternion Y a b c d ((x, y), (0, 0)) =
      ((a • x - c • y, a • y + c • x),
       (-Y.symm (b • y + d • x), -Y.symm (b • x - d • y))) := by
  apply Prod.ext
  · apply Prod.ext
    · change a • x + b • Y 0 + c • (-y) + d • Y 0 = _
      simp [sub_eq_add_neg, smul_neg]
    · change a • y + b • Y 0 + c • x + d • Y (-0) = _
      simp
  · apply Prod.ext
    · change a • (0 : Vec n) + b • (-Y.symm y) + c • (-(0 : Vec n)) +
        d • (-Y.symm x) = _
      simp [smul_neg, map_add, map_smul] <;> abel
    · change a • (0 : Vec n) + b • (-Y.symm x) + c • (0 : Vec n) +
        d • (-Y.symm (-y)) = _
      simp [smul_neg, map_smul, sub_eq_add_neg] <;> abel

private theorem solve_pair (x y a b c d : ℝ) (hne : x ≠ 0 ∨ y ≠ 0)
    (h₁ : a * x - b * y = c * x - d * y)
    (h₂ : a * y + b * x = c * y + d * x) : a = c ∧ b = d := by
  have hnorm : x ^ 2 + y ^ 2 ≠ 0 := by
    rcases hne with hx | hy
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy))
  have ha : (a - c) * (x ^ 2 + y ^ 2) = 0 := by
    linear_combination x * h₁ + y * h₂
  have hb : (b - d) * (x ^ 2 + y ^ 2) = 0 := by
    linear_combination x * h₂ - y * h₁
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hnorm),
    sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hnorm)⟩

private theorem compare_coefficients (Y : Imaginary n) (a b c d : ℝ)
    (x y : Vec n) (i : Fin n) (hne : x i ≠ 0 ∨ y i ≠ 0)
    (h : quaternion Y a b c d ((x, y), (0, 0)) =
      inversePeriodTwist Y ((x, y), (0, 0))) :
    a = weight ∧ b = 0 ∧ c = 0 ∧ d = -weight := by
  rw [← canonical_quaternion Y, quaternion_q, quaternion_q] at h
  obtain ⟨hq, hp⟩ := Prod.mk.inj h
  obtain ⟨h₀, h₂⟩ := Prod.mk.inj hq
  obtain ⟨h₃, h₁⟩ := Prod.mk.inj hp
  have hac := solve_pair (x i) (y i) a c weight 0 hne
    (congrFun h₀ i) (congrFun h₂ i)
  have hbd := solve_pair (x i) (y i) b d 0 (-weight) hne
    (congrFun (Y.symm.injective (neg_inj.mp h₁)) i)
    (congrFun (Y.symm.injective (neg_inj.mp h₃)) i)
  exact ⟨hac.1, hbd.1, hac.2, hbd.2⟩

private theorem remove_scalar {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {a : K} (ha : a ≠ 0) {v w : W} (h : a • v = a • w) : v = w := by
  have he := congrArg (fun z : W => a⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using he

/-- The equality of the two almost connections with a candidate inverse
twist, evaluated on every independent period direction. -/
def Reconstructs (X : RealEnd n) (Y : Imaginary n)
    (F : Vertical n → (Vertical n →ₗ[ℝ] Vertical n)) : Prop :=
  ∀ (z : Vertical n) (i j : Fin n), i ≤ j →
    part10 (JA Y) (-correction X Y (direction i j) z.2) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) •
        complexify (F z) (part10 (JB n) (realHiggs (direction i j) z.2))

private theorem away_from_zero (X : RealEnd n) (Y : Imaginary n)
    (a b c d : Vertical n → ℝ)
    (h : Reconstructs X Y (fun z => quaternion Y (a z) (b z) (c z) (d z)))
    (z : Vertical n) (hp : z.2 ≠ 0) :
    a z = weight ∧ b z = 0 ∧ c z = 0 ∧ d z = -weight := by
  have hex : ∃ i : Fin n, z.2.1 i ≠ 0 ∨ z.2.2 i ≠ 0 := by
    by_contra hn
    apply hp
    apply Prod.ext
    · funext i
      by_contra hi
      exact hn ⟨i, Or.inl hi⟩
    · funext i
      by_contra hi
      exact hn ⟨i, Or.inr hi⟩
  obtain ⟨i, hi⟩ := hex
  let V := direction i i
  have hs : (2 * Real.sqrt 2 : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 (by norm_num))
  have hs' : ((2 * Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro he
    exact hs (congrArg Complex.re he)
  have he := (h z i i le_rfl).symm.trans (complex_reconstruction X Y V z.2)
  have he' := remove_scalar hs' he
  have hr := congrArg realPart he'
  change quaternion Y (a z) (b z) (c z) (d z) ((2 : ℝ)⁻¹ • realHiggs V z.2) =
    betaRealInv Y ((2 : ℝ)⁻¹ • realHiggs V z.2) at hr
  rw [map_smul, map_smul] at hr
  have hq := remove_scalar (by norm_num : (2 : ℝ)⁻¹ ≠ 0) hr
  let x : Vec n := (2 : ℝ)⁻¹ • V z.2.2
  let y : Vec n := (-(2 : ℝ)⁻¹) • V z.2.1
  have hxy : x i ≠ 0 ∨ y i ≠ 0 := by
    rcases hi with hi | hi
    · right
      change (-(2 : ℝ)⁻¹) * direction i i z.2.1 i ≠ 0
      rw [direction_diag]
      exact mul_ne_zero (by norm_num) hi
    · left
      change (2 : ℝ)⁻¹ * direction i i z.2.2 i ≠ 0
      rw [direction_diag]
      exact mul_ne_zero (by norm_num) hi
  exact compare_coefficients Y (a z) (b z) (c z) (d z) x y i hxy hq

/-- A continuous coefficient determined off the zero section has the
same value at zero. The ray lies in a fixed cotangent fiber. -/
private theorem across_zero (q p w : Vec n × Vec n) (hw : w ≠ 0)
    (f : Vertical n → ℝ) (hf : Continuous f) (k : ℝ)
    (h : ∀ v, v ≠ 0 → f (q, v) = k) : f (q, p) = k := by
  by_cases hp : p = 0
  · subst p
    have hc₁ : Continuous (fun _ : ℝ => q) := continuous_const
    have hc₂ : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
    have hc : Continuous (fun t : ℝ => f (q, t • w)) := hf.comp (hc₁.prodMk hc₂)
    have ht : Tendsto (fun t : ℝ => f (q, t • w)) (𝓝[>] (0 : ℝ))
        (𝓝 (f (q, (0 : ℝ) • w))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_smul] at ht
    have he : (fun _ : ℝ => k) =ᶠ[𝓝[>] (0 : ℝ)] fun t => f (q, t • w) := by
      filter_upwards [self_mem_nhdsWithin] with t ht'
      exact (h _ (smul_ne_zero (ne_of_gt (show 0 < t from ht')) hw)).symm
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he)
  · exact h p hp

private theorem rigidity (X : RealEnd n) (Y : Imaginary n)
    (a b c d : Vertical n → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (h : Reconstructs X Y (fun z => quaternion Y (a z) (b z) (c z) (d z))) :
    ∀ z, quaternion Y (a z) (b z) (c z) (d z) = (betaRealInv Y).toLinearMap := by
  have hu := away_from_zero X Y a b c d h
  rintro ⟨q, p⟩
  by_cases hn : ∃ w : Vec n × Vec n, w ≠ 0
  · obtain ⟨w, hw⟩ := hn
    have ha' := across_zero q p w hw a ha weight (fun v hv => (hu (q, v) hv).1)
    have hb' := across_zero q p w hw b hb 0 (fun v hv => (hu (q, v) hv).2.1)
    have hc' := across_zero q p w hw c hc 0 (fun v hv => (hu (q, v) hv).2.2.1)
    have hd' := across_zero q p w hw d hd (-weight) (fun v hv => (hu (q, v) hv).2.2.2)
    rw [ha', hb', hc', hd']
    apply LinearMap.ext
    intro v
    exact canonical_quaternion Y v
  · have hs : ∀ w : Vec n × Vec n, w = 0 := by
      intro w
      by_contra hw
      exact hn ⟨w, hw⟩
    apply LinearMap.ext
    intro v
    apply Prod.ext <;> exact (hs _).trans (hs _).symm

/-- Restriction of a coefficient on the total period chart to one fiber. -/
def sliceAt (X : RealEnd n) (Y : Imaginary n) (a : PeriodChart n → ℝ)
    (z : Vertical n) : ℝ := a ((X, Y.toContinuousLinearMap), z)

private theorem slice_continuous (X : RealEnd n) (Y : Imaginary n)
    (hπ : Siegel X Y.toContinuousLinearMap) (a : PeriodChart n → ℝ)
    (ha : ContDiffOn ℝ ∞ a (chartDomain n)) : Continuous (sliceAt X Y a) := by
  have he : Continuous (fun z : Vertical n => ((X, Y.toContinuousLinearMap), z)) :=
    continuous_const.prodMk continuous_id
  exact ha.continuousOn.comp_continuous he (fun _ => hπ)

/-- Proposition 6.20 in period coordinates. The first conjunct identifies
the unique horizontal solution and all four complex coefficients of the
correction. The real isometry and its complex twist satisfy both
characterizations of Lemma 6.1. Translation of the real periods preserves
the correction and the Higgs field. The last two conjuncts establish
uniqueness, including on the zero section. -/
theorem symplecticConnection (X : RealEnd n) (Y : Imaginary n)
    (hπ : Siegel X Y.toContinuousLinearMap) :
    (∀ (z : Vertical n) (i j : Fin n), i ≤ j →
      let V := direction i j
      let p := z.2
      let w := period Y.toLinearEquiv X.toLinearMap z
      (∀ γ, SolvesSymplecticLift X V Y w.1.2 w.2.2 γ ↔
        γ = symplecticPeriodCorrection X V Y p) ∧
      correction X Y V p =
        ((-V p.2, V p.1), (-Y.symm (V p.2), -Y.symm (V p.1))) ∧
      (∀ l : Vec n →ₗ[ℝ] ℝ,
        readQP l (part10 (JA Y) (correction X Y V p)) =
          ((Complex.I * component l (V p.1, V p.2), 0),
           (0, Complex.I * component l (Y.symm (V p.1), Y.symm (V p.2)))) ∧
        readQP l (part10 (JB n) (realHiggs V p)) =
          ((-(Complex.I / 2) * component l (V p.1, V p.2), 0), (0, 0))) ∧
      -correction X Y V p = (2 * Real.sqrt 2) • betaRealInv Y (realHiggs V p) ∧
      part10 (JA Y) (-correction X Y V p) =
        ((2 * Real.sqrt 2 : ℝ) : ℂ) • betaComplexInv Y (part10 (JB n) (realHiggs V p))) ∧
    (∀ v, betaRealInv Y v =
      Real.sqrt (1 / 2) • (v - structureA Y.toLinearEquiv (structureB v))) ∧
    (∀ u v, hodgeMetric Y ((betaRealInv Y).symm u) ((betaRealInv Y).symm v) =
      hodgeMetric Y u v) ∧
    (∀ v, betaRealInv Y (JB n v) = JA Y (betaRealInv Y v)) ∧
    (∀ v : Vertical n,
      realIn v = part10 (JA Y) v + bar (part10 (JA Y) v) ∧
      complexify (JA Y) (part10 (JA Y) v) = Complex.I • part10 (JA Y) v ∧
      realIn v = part10 (JB n) v + bar (part10 (JB n) v) ∧
      complexify (JB n) (part10 (JB n) v) = Complex.I • part10 (JB n) v ∧
      betaComplexInv Y (part10 (JB n) v) = part10 (JA Y) (betaRealInv Y v)) ∧
    (∀ z : Complexified (Vertical n),
      betaComplexInv Y z = complexify (betaRealInv Y).toLinearMap z ∧
      (betaComplexInv Y).symm z = complexify (betaRealInv Y).symm.toLinearMap z ∧
      (complexify (JB n) z = Complex.I • z ↔
        complexify (JA Y) (betaComplexInv Y z) = Complex.I • betaComplexInv Y z)) ∧
    (∀ (v : Vertical n) (z : Complexified (Vertical n)), realIn v = z + bar z →
      realIn (betaRealInv Y v) = betaComplexInv Y z + bar (betaComplexInv Y z)) ∧
    (∀ (v : Vertical n) (z : Complexified (Vertical n)), realIn v = z + bar z →
      realIn ((betaRealInv Y).symm v) =
        (betaComplexInv Y).symm z + bar ((betaComplexInv Y).symm z)) ∧
    (∀ (z : Vertical n) (a b : Vec n),
      let t : Vertical n := ((z.1.1 + (a + X b), z.1.2 + Y b), z.2)
      let w := period Y.toLinearEquiv X.toLinearMap z
      period Y.toLinearEquiv X.toLinearMap t =
        ((w.1.1 + b, w.1.2), (w.2.1 + a, w.2.2)) ∧
      ∀ V : RealEnd n, correction X Y V t.2 = correction X Y V z.2 ∧
        realHiggs V t.2 = realHiggs V z.2) ∧
    (∀ a b c d : Vertical n → ℝ,
      Continuous a → Continuous b → Continuous c → Continuous d →
      Reconstructs X Y (fun z => quaternion Y (a z) (b z) (c z) (d z)) →
      ∀ z, quaternion Y (a z) (b z) (c z) (d z) = (betaRealInv Y).toLinearMap) ∧
    (∀ a b c d : PeriodChart n → ℝ,
      ContDiffOn ℝ ∞ a (chartDomain n) → ContDiffOn ℝ ∞ b (chartDomain n) →
      ContDiffOn ℝ ∞ c (chartDomain n) → ContDiffOn ℝ ∞ d (chartDomain n) →
      let F := fun z : Vertical n => quaternion Y (sliceAt X Y a z) (sliceAt X Y b z)
        (sliceAt X Y c z) (sliceAt X Y d z)
      Reconstructs X Y F → ∀ z, F z = (betaRealInv Y).toLinearMap) := by
  refine ⟨?_, ?_, ?_, intertwines Y, ?_, fun z => ⟨rfl, rfl, eigen_iff Y z⟩,
    real_correspondence Y, forward_correspondence Y, ?_, rigidity X Y, ?_⟩
  · intro z i j _hij
    let V := direction i j
    exact ⟨lift_equations X Y V z.2, ofPeriod_symplecticCorrection X V Y z.2,
      fun l => ⟨read_correction X Y V z.2 l, read_higgs V z.2 l⟩,
      periodTwist_reconstruction X V Y z.2, complex_reconstruction X Y V z.2⟩
  · intro v
    change weight • (v - structureA Y.toLinearEquiv (structureB v)) = _
    rw [weight_value]
  · intro u v
    have h := inverse_isometry Y hπ.2.1 ((betaRealInv Y).symm u) ((betaRealInv Y).symm v)
    simpa only [LinearEquiv.apply_symm_apply] using h.symm
  · intro v
    exact ⟨part10_real (JA Y) v,
      part10_eigen (JA Y) (fun w => structureA_sq Y.toLinearEquiv w) v,
      part10_real (JB n) v, part10_eigen (JB n) (fun w => structureB_sq w) v,
      complex_part10 Y v⟩
  · intro z a b
    refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
    change ((Y.symm (z.1.2 + Y b), -z.2.1),
      (z.1.1 + (a + X b) - X (Y.symm (z.1.2 + Y b)), X z.2.1 - Y z.2.2)) =
      ((Y.symm z.1.2 + b, -z.2.1),
       (z.1.1 - X (Y.symm z.1.2) + a, X z.2.1 - Y z.2.2))
    rw [map_add Y.symm, ContinuousLinearEquiv.symm_apply_apply, map_add X,
      show z.1.1 + (a + X b) - (X (Y.symm z.1.2) + X b) =
        z.1.1 - X (Y.symm z.1.2) + a by abel]
  · intro a b c d ha hb hc hd
    exact rigidity X Y (sliceAt X Y a) (sliceAt X Y b) (sliceAt X Y c) (sliceAt X Y d)
      (slice_continuous X Y hπ a ha) (slice_continuous X Y hπ b hb)
      (slice_continuous X Y hπ c hc) (slice_continuous X Y hπ d hd)

end NzLean.VariationNonabelianHodgeStructure.Proposition620

end
