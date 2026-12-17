import ComplexFiberBundle.Geometry.PeriodMaps.PeriodSymplectic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv:2602.13838v3, Lemma 6.21, Cotangent bundles of abelian varieties.

We use the marked Siegel family, with the real cotangent coordinates and
symplectic correction of NonlinearHodge.PaperGeometry.PeriodCoordinates.
The relative tangent frame descends through the translations defining the
abelian variety. Its first and second summands are E_ab and E_fib.
-/

noncomputable section

open scoped BigOperators ContDiff
open NonlinearHodge.PaperGeometry.PeriodCoordinates

namespace NzLean.VariationNonabelianHodgeStructure.Lemma621

set_option maxHeartbeats 2700000

abbrev Row (k : ℕ) := Fin k → ℝ
abbrev Plane (k : ℕ) := Row k × Row k
abbrev Vert (k : ℕ) := Coordinates (Row k)
abbrev Operator (k : ℕ) := Row k →L[ℝ] Row k
abbrev VAut (k : ℕ) := Vert k ≃ₗ[ℝ] Vert k
abbrev FAut (k : ℕ) := Plane k ≃ₗ[ℝ] Plane k

variable {k : ℕ}

def pair (u v : Row k) : ℝ := ∑ i, u i * v i

def SymmetricOp (V : Operator k) : Prop :=
  ∀ u v : Row k, pair (V u) v = pair u (V v)

/-- A period matrix X + iY in the Siegel upper half space. The invertible
imaginary part is recorded as a continuous linear equivalence. -/
structure Period (k : ℕ) where
  X : Operator k
  Y : Row k ≃L[ℝ] Row k
  symmetricX : SymmetricOp X
  symmetricY : SymmetricOp Y.toContinuousLinearMap
  positiveY : ∀ u : Row k, u ≠ 0 → 0 < pair (Y u) u

def intRow (m : Fin k → ℤ) : Row k := fun i => (m i : ℝ)

/-- Translation by m + Πn in real and imaginary coordinates. -/
def deck (P : Period k) (q r : Plane k) : Prop :=
  ∃ m n : Fin k → ℤ,
    r = q + (intRow m + P.X (intRow n), P.Y (intRow n))

abbrev Torus (P : Period k) := Quot (deck P)

/-- The total space with fiber A_Π × ℂᵏ. -/
structure Total (k : ℕ) where
  base : Period k
  a : Torus base
  p : Plane k

def liftPoint (P : Period k) (q p : Plane k) : Total k :=
  ⟨P, Quot.mk (deck P) q, p⟩

private lemma torus_lift (P : Period k) (a : Torus P) :
    ∃ q : Plane k, Quot.mk (deck P) q = a := by
  induction a using Quot.ind
  exact ⟨_, rfl⟩

/-- Smoothness of a linear field in the descended relative coordinate frame.
We test its columns on smooth lifts to the period and cotangent coordinates.
The invertible Y coordinate uses the graph realization (Y,Y⁻¹) of GL.
Testing fixed vectors suffices since these frames are finite dimensional. -/
def SmoothField {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Total k → (E ≃ₗ[ℝ] E)) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s : Set H) (P : H → Period k) (q p : H → Plane k),
    ContDiffOn ℝ ∞ (fun t => (P t).X) s →
    ContDiffOn ℝ ∞ (fun t => (P t).Y.toContinuousLinearMap) s →
    ContDiffOn ℝ ∞ (fun t => (P t).Y.symm.toContinuousLinearMap) s →
    ContDiffOn ℝ ∞ q s → ContDiffOn ℝ ∞ p s →
    ∀ v : E, ContDiffOn ℝ ∞ (fun t => F (liftPoint (P t) (q t) (p t)) v) s

private lemma pair_swap (u v : Row k) : pair u v = pair v u := by
  unfold pair
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private lemma pair_zero_left (v : Row k) : pair 0 v = 0 := by
  simp [pair]

private lemma pair_zero_right (v : Row k) : pair v 0 = 0 := by
  simp [pair]

private lemma pair_add_left (u v w : Row k) :
    pair (u + v) w = pair u w + pair v w := by
  simp [pair, add_mul, Finset.sum_add_distrib]

private lemma pair_add_right (u v w : Row k) :
    pair u (v + w) = pair u v + pair u w := by
  simp [pair, mul_add, Finset.sum_add_distrib]

private lemma pair_sub_left (u v w : Row k) :
    pair (u - v) w = pair u w - pair v w := by
  simp [pair, sub_mul, Finset.sum_sub_distrib]

private lemma pair_sub_right (u v w : Row k) :
    pair u (v - w) = pair u v - pair u w := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

private lemma pair_smul_left (r : ℝ) (u v : Row k) :
    pair (r • u) v = r * pair u v := by
  simp [pair, Finset.mul_sum, mul_assoc]

private lemma pair_smul_right (r : ℝ) (u v : Row k) :
    pair u (r • v) = r * pair u v := by
  rw [pair_swap u (r • v), pair_smul_left, pair_swap v u]

private lemma pair_pos {v : Row k} (hv : v ≠ 0) : 0 < pair v v := by
  have h : ∃ i, v i ≠ 0 := by
    by_contra hn
    apply hv
    funext i
    by_contra hi
    exact hn ⟨i, hi⟩
  obtain ⟨i, hi⟩ := h
  unfold pair
  apply Finset.sum_pos'
  · intro j _
    exact mul_self_nonneg (v j)
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    simpa only [pow_two] using sq_pos_of_ne_zero hi

/-- The identification q ↦ Y⁻¹ conjugate(q) used in J_A J_B. -/
def frame (P : Period k) : FAut k where
  toFun u := (P.Y.symm u.1, -P.Y.symm u.2)
  invFun u := (P.Y u.1, -P.Y u.2)
  left_inv := by
    rintro ⟨a,b⟩
    simp only [map_neg, ContinuousLinearEquiv.apply_symm_apply, neg_neg]
  right_inv := by
    rintro ⟨a,b⟩
    simp only [map_neg, ContinuousLinearEquiv.symm_apply_apply, neg_neg]
  map_add' := by
    intro u v
    apply Prod.ext
    · exact map_add P.Y.symm u.1 v.1
    · change -(P.Y.symm (u.2 + v.2)) = -(P.Y.symm u.2) + -(P.Y.symm v.2)
      rw [map_add]
      abel
  map_smul' := by
    intro r u
    apply Prod.ext
    · exact map_smul P.Y.symm r u.1
    · change -(P.Y.symm (r • u.2)) = r • (-(P.Y.symm u.2))
      rw [map_smul, smul_neg]

def fiberPair (P : Period k) (u v : Plane k) : ℝ :=
  pair (P.Y u.1) v.1 + pair (P.Y u.2) v.2

/-- In the q,p splitting, twice the metric has the blocks Y⁻¹ and Y.
The conjugations in the first block cancel in the real pairing. -/
def metric (P : Period k) (u v : Vert k) : ℝ :=
  (fiberPair P (frame P u.1) (frame P v.1) + fiberPair P u.2 v.2) / 2

def PreservesMetric (P : Period k) (B : VAut k) : Prop :=
  ∀ u v : Vert k, metric P (B u) (B v) = metric P u v

def fiberJ (v : Plane k) : Plane k := (-v.2, v.1)

/-- The real coefficient of ∂_A − ∂_{ω^A} on a symmetric period direction. -/
def connectionGap (x : Total k) (V : Operator k) : Vert k :=
  -ofPeriod x.base.Y.toLinearEquiv x.base.X.toLinearMap
    (symplecticPeriodCorrection x.base.X V x.base.Y x.p)

/-- Evaluation of the twisted identity on V + iW. Multiplication by i on
the two sides uses J_A and J_B respectively before applying B⁻¹. -/
def ConnectionIdentity (x : Total k) (B : VAut k) : Prop :=
  ∀ V W : Operator k, SymmetricOp V → SymmetricOp W →
    connectionGap x V + structureA x.base.Y.toLinearEquiv (connectionGap x W) =
      (2 * Real.sqrt 2) • B.symm
        (realHiggs V x.p + structureB (realHiggs W x.p))

private lemma fiber_zero_left (P : Period k) (v : Plane k) :
    fiberPair P 0 v = 0 := by
  change pair (P.Y 0) v.1 + pair (P.Y 0) v.2 = 0
  simp only [map_zero, pair_zero_left, add_zero]

private lemma fiber_zero_right (P : Period k) (v : Plane k) :
    fiberPair P v 0 = 0 := by
  change pair (P.Y v.1) 0 + pair (P.Y v.2) 0 = 0
  simp only [pair_zero_right, add_zero]

private lemma fiber_definite (P : Period k) (v : Plane k)
    (h : fiberPair P v v = 0) : v = 0 := by
  have hn (a : Row k) : 0 ≤ pair (P.Y a) a := by
    by_cases ha : a = 0
    · simp [ha, pair_zero_right]
    · exact (P.positiveY a ha).le
  apply Prod.ext
  · change v.1 = 0
    by_contra h1
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (P.positiveY v.1 h1) (hn v.2))) h
  · change v.2 = 0
    by_contra h2
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (hn v.1) (P.positiveY v.2 h2))) h

private lemma fiber_smul_right (P : Period k) (r : ℝ) (u v : Plane k) :
    fiberPair P u (r • v) = r * fiberPair P u v := by
  change pair (P.Y u.1) (r • v.1) + pair (P.Y u.2) (r • v.2) =
    r * (pair (P.Y u.1) v.1 + pair (P.Y u.2) v.2)
  rw [pair_smul_right, pair_smul_right, mul_add]

private lemma pair_cross (P : Period k) (a b c d : Row k) :
    pair (P.Y (a - b)) (c - d) + pair (P.Y (b + a)) (d + c) =
      2 * (pair (P.Y a) c + pair (P.Y b) d) := by
  rw [map_sub, map_add]
  simp only [pair_sub_left, pair_sub_right, pair_add_left, pair_add_right]
  ring

private lemma fiber_cross (P : Period k) (a b c d : Plane k) :
    fiberPair P (a - b) (c - d) + fiberPair P (b + a) (d + c) =
      2 * (fiberPair P a c + fiberPair P b d) := by
  change (pair (P.Y (a.1 - b.1)) (c.1 - d.1) +
      pair (P.Y (a.2 - b.2)) (c.2 - d.2)) +
    (pair (P.Y (b.1 + a.1)) (d.1 + c.1) +
      pair (P.Y (b.2 + a.2)) (d.2 + c.2)) = _
  rw [add_add_add_comm, pair_cross, pair_cross]
  unfold fiberPair
  ring

private def scale : ℝ := (Real.sqrt 2)⁻¹

private lemma scale_sq : scale * scale = (2 : ℝ)⁻¹ := by
  unfold scale
  rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma root_scale : Real.sqrt 2 * scale = 1 := by
  unfold scale
  exact mul_inv_cancel₀ (by positivity)

private lemma half_add (u : Plane k) : scale • (scale • (u + u)) = u := by
  rw [smul_smul, scale_sq, ← two_smul ℝ u, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

private lemma unmix_sub (u v : Plane k) :
    scale • (scale • (u - v) + scale • (v + u)) = u := by
  rw [← smul_add, show u - v + (v + u) = u + u by abel, half_add]

private lemma unmix_add (u v : Plane k) :
    scale • (scale • (u + v) - scale • (v - u)) = u := by
  rw [← smul_sub, show u + v - (v - u) = u + u by abel, half_add]

/-- The linear equivalence underlying the project's inversePeriodTwist. -/
private def canonical (P : Period k) : VAut k where
  toFun z := (scale • (z.1 - (frame P).symm z.2),
    scale • (z.2 + frame P z.1))
  invFun z := (scale • (z.1 + (frame P).symm z.2),
    scale • (z.2 - frame P z.1))
  left_inv := by
    intro z
    apply Prod.ext
    · change scale • (scale • (z.1 - (frame P).symm z.2) +
        (frame P).symm (scale • (z.2 + frame P z.1))) = z.1
      rw [map_smul, map_add, LinearEquiv.symm_apply_apply, unmix_sub]
    · change scale • (scale • (z.2 + frame P z.1) -
        frame P (scale • (z.1 - (frame P).symm z.2))) = z.2
      rw [map_smul, map_sub, LinearEquiv.apply_symm_apply, unmix_add]
  right_inv := by
    intro z
    apply Prod.ext
    · change scale • (scale • (z.1 + (frame P).symm z.2) -
        (frame P).symm (scale • (z.2 - frame P z.1))) = z.1
      rw [map_smul, map_sub, LinearEquiv.symm_apply_apply, unmix_add]
    · change scale • (scale • (z.2 - frame P z.1) +
        frame P (scale • (z.1 + (frame P).symm z.2))) = z.2
      rw [map_smul, map_add, LinearEquiv.apply_symm_apply, unmix_sub]
  map_add' := by
    intro u v
    apply Prod.ext
    · change scale • ((u.1 + v.1) - (frame P).symm (u.2 + v.2)) =
        scale • (u.1 - (frame P).symm u.2) + scale • (v.1 - (frame P).symm v.2)
      rw [map_add, ← smul_add]
      congr 1
      abel
    · change scale • ((u.2 + v.2) + frame P (u.1 + v.1)) =
        scale • (u.2 + frame P u.1) + scale • (v.2 + frame P v.1)
      rw [map_add, ← smul_add]
      congr 1
      abel
  map_smul' := by
    intro r u
    apply Prod.ext
    · change scale • (r • u.1 - (frame P).symm (r • u.2)) =
        r • (scale • (u.1 - (frame P).symm u.2))
      rw [map_smul, ← smul_sub, smul_comm scale r]
    · change scale • (r • u.2 + frame P (r • u.1)) =
        r • (scale • (u.2 + frame P u.1))
      rw [map_smul, ← smul_add, smul_comm scale r]

private lemma canonical_eq (P : Period k) (v : Vert k) :
    canonical P v = inversePeriodTwist P.Y v := by
  have h : structureA P.Y.toLinearEquiv (structureB v) =
      ((frame P).symm v.2, -(frame P v.1)) := by
    change ((P.Y v.2.1, P.Y (-v.2.2)),
        (-(P.Y.symm v.1.1), -(P.Y.symm (-v.1.2)))) =
      ((P.Y v.2.1, -(P.Y v.2.2)),
        (-(P.Y.symm v.1.1), -(-(P.Y.symm v.1.2))))
    simp only [map_neg]
  rw [inversePeriodTwist, h]
  change (scale • (v.1 - (frame P).symm v.2), scale • (v.2 + frame P v.1)) =
    (scale • (v.1 - (frame P).symm v.2), scale • (v.2 - -(frame P v.1)))
  rw [sub_neg_eq_add]

private def realA (P : Period k) : Vert k →ₗ[ℝ] Vert k where
  toFun := structureA P.Y.toLinearEquiv
  map_add' a b := by simp [structureA, map_add, add_comm]
  map_smul' r a := by simp [structureA, map_smul, smul_neg]

private lemma canonical_complex (P : Period k) (v : Vert k) :
    canonical P (structureB v) = structureA P.Y.toLinearEquiv (canonical P v) := by
  rw [canonical_eq, canonical_eq]
  change scale • (structureB v - realA P (structureB (structureB v))) =
    realA P (scale • (v - realA P (structureB v)))
  have h : realA P (realA P (structureB v)) = -structureB v :=
    structureA_sq P.Y.toLinearEquiv (structureB v)
  rw [structureB_sq, map_neg, map_smul, map_sub, h,
    sub_neg_eq_add, sub_neg_eq_add, add_comm]

private lemma fiber_scaled (P : Period k) (u v : Plane k) :
    fiberPair P (scale • u) (scale • v) = (2 : ℝ)⁻¹ * fiberPair P u v := by
  change pair (P.Y (scale • u.1)) (scale • v.1) +
    pair (P.Y (scale • u.2)) (scale • v.2) =
    (2 : ℝ)⁻¹ * (pair (P.Y u.1) v.1 + pair (P.Y u.2) v.2)
  simp only [map_smul, pair_smul_left, pair_smul_right]
  rw [← scale_sq]
  ring

private lemma canonical_metric (P : Period k) (u v : Vert k) :
    metric P (canonical P u) (canonical P v) = metric P u v := by
  change (fiberPair P (frame P (scale • (u.1 - (frame P).symm u.2)))
      (frame P (scale • (v.1 - (frame P).symm v.2))) +
    fiberPair P (scale • (u.2 + frame P u.1)) (scale • (v.2 + frame P v.1))) / 2 =
    (fiberPair P (frame P u.1) (frame P v.1) + fiberPair P u.2 v.2) / 2
  simp only [map_smul, map_sub, LinearEquiv.apply_symm_apply, fiber_scaled]
  rw [← mul_add, fiber_cross]
  ring

private lemma inverse_metric {P : Period k} {F : VAut k}
    (h : PreservesMetric P F) : PreservesMetric P F.symm := by
  intro u v
  simpa only [LinearEquiv.apply_symm_apply] using (h (F.symm u) (F.symm v)).symm

/-- Φ = β_can ∘ β⁻¹. -/
private def gauge (P : Period k) (B : VAut k) : VAut k :=
  B.symm.trans (canonical P).symm

private lemma factor_gauge (P : Period k) (B : VAut k) (v : Vert k) :
    canonical P (gauge P B v) = B.symm v :=
  (canonical P).apply_symm_apply (B.symm v)

private lemma gauge_metric {P : Period k} {B : VAut k}
    (h : PreservesMetric P B) : PreservesMetric P (gauge P B) := by
  intro u v
  rw [← canonical_metric P (gauge P B u) (gauge P B v), factor_gauge, factor_gauge]
  exact inverse_metric h u v

private lemma gauge_complex (P : Period k) (B : VAut k)
    (h : ∀ z, B (structureA P.Y.toLinearEquiv z) = structureB (B z)) (v : Vert k) :
    gauge P B (structureB v) = structureB (gauge P B v) := by
  apply (canonical P).injective
  rw [factor_gauge, canonical_complex, factor_gauge]
  apply B.injective
  rw [B.apply_symm_apply, h, B.apply_symm_apply]

private lemma gauge_fixed_iff (P : Period k) (B : VAut k) (v : Vert k) :
    gauge P B v = v ↔ B (canonical P v) = v := by
  constructor
  · intro h
    have e := factor_gauge P B v
    rw [h] at e
    rw [e, B.apply_symm_apply]
  · intro h
    apply (canonical P).injective
    rw [factor_gauge]
    apply B.injective
    rw [B.apply_symm_apply, h]

private lemma cancelScale {E : Type} [AddCommGroup E] [Module ℝ E]
    {r : ℝ} (hr : r ≠ 0) {u v : E} (h : r • u = r • v) : u = v := by
  have e := congrArg (fun w : E => r⁻¹ • w) h
  simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using e

/-- The existing reconstruction theorem identifies the two inverse twists
on each real Higgs coefficient. -/
private lemma gauge_higgs (x : Total k) (B : VAut k) (h : ConnectionIdentity x B)
    (V : Operator k) (hV : SymmetricOp V) :
    gauge x.base B (realHiggs V x.p) = realHiggs V x.p := by
  have hs : SymmetricOp (0 : Operator k) := by
    intro u v
    change pair (0 : Row k) v = pair u 0
    rw [pair_zero_left, pair_zero_right]
  have ht : realHiggs (0 : Operator k) x.p = 0 := by
    simp [realHiggs]
  have hd : connectionGap x 0 = 0 := by
    rw [connectionGap, periodTwist_reconstruction, ht, ← canonical_eq x.base,
      map_zero, smul_zero]
  have ha : structureA x.base.Y.toLinearEquiv (0 : Vert k) = 0 :=
    map_zero (realA x.base)
  have hb : structureB (0 : Vert k) = 0 := by simp [structureB]
  have e := h V 0 hV hs
  rw [hd, ha, add_zero, ht, hb, add_zero] at e
  apply (canonical x.base).injective
  rw [factor_gauge, canonical_eq]
  apply cancelScale (show (2 : ℝ) * Real.sqrt 2 ≠ 0 by positivity)
  exact e.symm.trans (periodTwist_reconstruction x.base.X V x.base.Y x.p)

/- Rank-one symmetric matrices vvᵀ give the spanning argument. For a
nonzero complex coefficient, its real vector and J_B times that vector
recover the real axis in direction v. -/
private def rankOne (v : Row k) : Operator k :=
  let L : Row k →ₗ[ℝ] Row k :=
    { toFun := fun w => pair v w • v
      map_add' := by
        intro a b
        change pair v (a + b) • v = pair v a • v + pair v b • v
        rw [pair_add_right, add_smul]
      map_smul' := by
        intro r w
        change pair v (r • w) • v = r • (pair v w • v)
        rw [pair_smul_right, mul_smul] }
  L.toContinuousLinearMap

private lemma rankOne_apply (v w : Row k) : rankOne v w = pair v w • v := rfl

private lemma rankOne_symmetric (v : Row k) : SymmetricOp (rankOne v) := by
  intro a b
  rw [rankOne_apply, rankOne_apply, pair_smul_left, pair_smul_right,
    pair_swap a v, mul_comm]

private def axis (v : Row k) : Vert k := ((v,0),0)

private def lineVec (v : Row k) (a b : ℝ) : Vert k := ((a • v,b • v),0)

private lemma axis_add (u v : Row k) : axis (u + v) = axis u + axis v := by
  change ((u + v, (0 : Row k)), (0 : Plane k)) =
    ((u + v, (0 : Row k) + 0), (0 : Plane k) + 0)
  simp only [add_zero]

private lemma recover_axis (v : Row k) (a b : ℝ) :
    a • lineVec v a b - b • structureB (lineVec v a b) =
      (a * a + b * b) • axis v := by
  apply Prod.ext
  · apply Prod.ext
    · change a • (a • v) - b • (-(b • v)) = (a * a + b * b) • v
      rw [smul_neg, sub_neg_eq_add, smul_smul, smul_smul, add_smul]
    · change a • (b • v) - b • (a • v) = (a * a + b * b) • (0 : Row k)
      rw [smul_comm a b, sub_self, smul_zero]
  · change a • (0 : Plane k) - b • (-(0 : Row k), (0 : Row k)) =
      (a * a + b * b) • (0 : Plane k)
    rw [neg_zero]
    change a • (0 : Plane k) - b • (0 : Plane k) = (a * a + b * b) • (0 : Plane k)
    simp only [smul_zero, sub_zero]

private lemma fix_line (F : VAut k)
    (hj : ∀ z, F (structureB z) = structureB (F z))
    (v : Row k) (a b : ℝ) (hn : a ≠ 0 ∨ b ≠ 0)
    (hf : F (lineVec v a b) = lineVec v a b) : F (axis v) = axis v := by
  have pos (r : ℝ) (hr : r ≠ 0) : 0 < r * r := by
    simpa only [pow_two] using sq_pos_of_ne_zero hr
  have hp : a * a + b * b ≠ 0 := by
    rcases hn with ha | hb
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (pos a ha) (mul_self_nonneg b))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_self_nonneg a) (pos b hb))
  apply cancelScale hp
  rw [← map_smul F, ← recover_axis v a b, map_sub, map_smul, map_smul, hj, hf]

private lemma fix_rank (F : VAut k)
    (hj : ∀ z, F (structureB z) = structureB (F z)) (p : Plane k)
    (hh : ∀ V : Operator k, SymmetricOp V → F (realHiggs V p) = realHiggs V p)
    (v : Row k) (hv : pair v p.1 ≠ 0 ∨ pair v p.2 ≠ 0) : F (axis v) = axis v := by
  have e : realHiggs (rankOne v) p =
      lineVec v ((2 : ℝ)⁻¹ * pair v p.2) (-(2 : ℝ)⁻¹ * pair v p.1) := by
    simp only [realHiggs, rankOne_apply, lineVec, mul_smul]
    rfl
  have h := hh (rankOne v) (rankOne_symmetric v)
  rw [e] at h
  refine fix_line F hj v ((2 : ℝ)⁻¹ * pair v p.2) (-(2 : ℝ)⁻¹ * pair v p.1) ?_ h
  rcases hv with h1 | h2
  · exact Or.inr (mul_ne_zero (by norm_num) h1)
  · exact Or.inl (mul_ne_zero (by norm_num) h2)

private lemma extend_axes (F : VAut k) (y : Row k) (hy : y ≠ 0)
    (h : ∀ v, pair v y ≠ 0 → F (axis v) = axis v) :
    ∀ v : Row k, F (axis v) = axis v := by
  intro v
  by_cases hv : pair v y = 0
  · have hy' := ne_of_gt (pair_pos hy)
    have hsum : pair (v + y) y ≠ 0 := by
      rw [pair_add_left, hv, zero_add]
      exact hy'
    have e := h (v + y) hsum
    rw [axis_add, map_add, h y hy'] at e
    exact add_right_cancel e
  · exact h v hv

private lemma fix_abelian_nonzero (F : VAut k)
    (hj : ∀ z, F (structureB z) = structureB (F z))
    (p : Plane k) (hp : p ≠ 0)
    (hh : ∀ V : Operator k, SymmetricOp V → F (realHiggs V p) = realHiggs V p)
    (u : Plane k) : F (u,0) = (u,0) := by
  have ha : ∀ v : Row k, F (axis v) = axis v := by
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h => hp (Prod.ext h1 h)
      exact extend_axes F p.2 h2 (fun v hv => fix_rank F hj p hh v (Or.inr hv))
    · exact extend_axes F p.1 h1 (fun v hv => fix_rank F hj p hh v (Or.inl hv))
  have e : ((u,0) : Vert k) = axis u.1 + structureB (axis u.2) := by
    apply Prod.ext
    · apply Prod.ext
      · change u.1 = u.1 + -(0 : Row k)
        rw [neg_zero, add_zero]
      · change u.2 = (0 : Row k) + u.2
        rw [zero_add]
    · change (0 : Plane k) = (0 : Plane k) + (-(0 : Row k), (0 : Row k))
      rw [neg_zero, zero_add]
      rfl
  rw [e, map_add, hj, ha, ha]

/-- Extend across the zero section using continuity of the given forward
isometry along t ↦ (Π,q,tu). No regularity of its inverse is assumed. -/
private lemma extend_zero (B : Total k → VAut k) (hs : SmoothField B)
    (h : ∀ x : Total k, x.p ≠ 0 → ∀ u : Plane k,
      gauge x.base (B x) (u,0) = (u,0))
    (x : Total k) (u : Plane k) : gauge x.base (B x) (u,0) = (u,0) := by
  rcases x with ⟨P,a,p⟩
  obtain ⟨q,rfl⟩ := torus_lift P a
  by_cases hp : p = 0
  · subst p
    by_cases hu : u = 0
    · subst u
      exact map_zero (gauge P (B (liftPoint P q 0)))
    apply (gauge_fixed_iff P (B (liftPoint P q 0)) (u,0)).mpr
    let S : Set ℝ := {t | B (liftPoint P q (t • u)) (canonical P (u,0)) = (u,0)}
    have hpath : ContDiffOn ℝ ∞ (fun t : ℝ => t • u) Set.univ := by
      have hi : ContDiffOn ℝ ∞ (fun t : ℝ => t) Set.univ := contDiffOn_id
      have hc : ContDiffOn ℝ ∞ (fun _ : ℝ => u) Set.univ := contDiffOn_const
      exact hi.smul hc
    have hf : ContDiffOn ℝ ∞ (fun t : ℝ =>
        B (liftPoint P q (t • u)) (canonical P (u,0))) Set.univ :=
      hs (Set.univ : Set ℝ) (fun _ => P) (fun _ => q) (fun t => t • u)
        contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const hpath
        (canonical P (u,0))
    have hc : IsClosed S := isClosed_eq (contDiffOn_univ.mp hf).continuous continuous_const
    have hsub : Set.Ioi (0 : ℝ) ⊆ S := by
      intro t ht
      have hne : t • u ≠ 0 := by
        intro he
        apply hu
        apply cancelScale (ne_of_gt (show 0 < t from ht))
        rw [he, smul_zero]
      exact (gauge_fixed_iff P (B (liftPoint P q (t • u))) (u,0)).mp
        (h (liftPoint P q (t • u)) hne u)
    have hcl := closure_minimal hsub hc
    rw [closure_Ioi] at hcl
    have h0 := hcl (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by simp)
    change B (liftPoint P q ((0 : ℝ) • u)) (canonical P (u,0)) = (u,0) at h0
    rw [zero_smul] at h0
    exact h0
  · exact h (liftPoint P q p) hp u

/-- Orthogonality forces the other summand to be invariant. -/
private lemma fiber_stable {P : Period k} {F : VAut k}
    (hi : PreservesMetric P F) (hf : ∀ u : Plane k, F (u,0) = (u,0))
    (v : Plane k) : (F (0,v)).1 = 0 := by
  let a := (F (0,v)).1
  have h := hi (a,0) (0,v)
  rw [hf] at h
  change (fiberPair P (frame P a) (frame P a) + fiberPair P 0 (F (0,v)).2) / 2 =
    (fiberPair P (frame P a) (frame P 0) + fiberPair P 0 v) / 2 at h
  simp only [map_zero, fiber_zero_left, fiber_zero_right, add_zero, zero_div] at h
  have he : fiberPair P (frame P a) (frame P a) = 0 := by linarith
  apply (frame P).injective
  rw [map_zero]
  exact fiber_definite P (frame P a) he

/-- The restriction to the fiber is an equivalence because the inverse
also fixes the abelian summand and preserves its orthogonal complement. -/
private def restrictFiber {P : Period k} {F : VAut k}
    (hi : PreservesMetric P F) (hf : ∀ u : Plane k, F (u,0) = (u,0)) : FAut k where
  toFun v := (F (0,v)).2
  invFun v := (F.symm (0,v)).2
  left_inv := by
    intro v
    have e : ((0,(F (0,v)).2) : Vert k) = F (0,v) :=
      Prod.ext (fiber_stable hi hf v).symm rfl
    change (F.symm (0,(F (0,v)).2)).2 = v
    rw [e, F.symm_apply_apply]
  right_inv := by
    intro v
    have hs : ∀ u : Plane k, F.symm (u,0) = (u,0) := by
      intro u
      apply F.injective
      rw [F.apply_symm_apply, hf]
    have e : ((0,(F.symm (0,v)).2) : Vert k) = F.symm (0,v) :=
      Prod.ext (fiber_stable (inverse_metric hi) hs v).symm rfl
    change (F (0,(F.symm (0,v)).2)).2 = v
    rw [e, F.apply_symm_apply]
  map_add' := by
    intro u v
    have e : ((0,u + v) : Vert k) = (0,u) + (0,v) := by
      apply Prod.ext
      · exact (zero_add (0 : Plane k)).symm
      · rfl
    change (F (0,u + v)).2 = (F (0,u)).2 + (F (0,v)).2
    rw [e, map_add]
    rfl
  map_smul' := by
    intro r u
    have e : ((0,r • u) : Vert k) = r • ((0,u) : Vert k) := by
      apply Prod.ext
      · change (0 : Plane k) = r • (0 : Plane k)
        rw [smul_zero]
      · rfl
    change (F (0,r • u)).2 = r • (F (0,u)).2
    rw [e, map_smul]
    rfl

private lemma block_form {P : Period k} {F : VAut k}
    (hi : PreservesMetric P F) (hf : ∀ u : Plane k, F (u,0) = (u,0))
    (z : Vert k) : F z = (z.1, restrictFiber hi hf z.2) := by
  rcases z with ⟨u,v⟩
  change F (u,v) = (u,(F (0,v)).2)
  have e : ((u,v) : Vert k) = (u,0) + (0,v) := by
    apply Prod.ext
    · exact (add_zero u).symm
    · exact (zero_add v).symm
  rw [e, map_add, hf]
  apply Prod.ext
  · change u + (F (0,v)).1 = u
    rw [fiber_stable hi hf, add_zero]
  · exact zero_add _

/- Smoothness can be obtained from the entries of B itself. Lowering a
fiber index gives the following identity, and raising it uses Y⁻¹. -/
private lemma lower_identity {P : Period k} {B : VAut k} {U : FAut k}
    (hi : PreservesMetric P B)
    (hf : ∀ z : Vert k, B.symm z = canonical P (z.1,U z.2))
    (u v : Plane k) :
    fiberPair P u (U v) = Real.sqrt 2 * fiberPair P (B (0,u)).2 v := by
  have e := hi (0,u) (B.symm (0,v))
  rw [B.apply_symm_apply, hf] at e
  change (fiberPair P (frame P (B (0,u)).1) (frame P 0) +
      fiberPair P (B (0,u)).2 v) / 2 =
    (fiberPair P (frame P 0) (frame P (canonical P (0,U v)).1) +
      fiberPair P u (scale • (U v + frame P 0))) / 2 at e
  simp only [map_zero, fiber_zero_left, fiber_zero_right, zero_add, add_zero,
    fiber_smul_right] at e
  have he : fiberPair P (B (0,u)).2 v = scale * fiberPair P u (U v) := by linarith
  rw [he, ← mul_assoc, root_scale, one_mul]

private def unitRow (i : Fin k) : Row k := fun j => if j = i then 1 else 0

private lemma unit_pair (i : Fin k) (v : Row k) : pair (unitRow i) v = v i := by
  unfold pair
  rw [Finset.sum_eq_single i]
  · simp [unitRow]
  · intro j _ h
    simp [unitRow, h]
  · simp

private lemma fiber_eval_first (P : Period k) (i : Fin k) (v : Plane k) :
    fiberPair P (unitRow i,0) v = P.Y v.1 i := by
  have h : pair (P.Y (unitRow i)) v.1 = pair (unitRow i) (P.Y v.1) :=
    P.symmetricY (unitRow i) v.1
  change pair (P.Y (unitRow i)) v.1 + pair (P.Y 0) v.2 = _
  rw [h, unit_pair, map_zero, pair_zero_left, add_zero]

private lemma fiber_eval_second (P : Period k) (i : Fin k) (v : Plane k) :
    fiberPair P (0,unitRow i) v = P.Y v.2 i := by
  have h : pair (P.Y (unitRow i)) v.2 = pair (unitRow i) (P.Y v.2) :=
    P.symmetricY (unitRow i) v.2
  change pair (P.Y 0) v.1 + pair (P.Y (unitRow i)) v.2 = _
  rw [h, unit_pair, map_zero, pair_zero_left, zero_add]

private def pairFunctional (w : Row k) : Row k →L[ℝ] ℝ :=
  let L : Row k →ₗ[ℝ] ℝ :=
    { toFun := fun v => pair v w
      map_add' := fun u v => pair_add_left u v w
      map_smul' := fun r u => pair_smul_left r u w }
  L.toContinuousLinearMap

private lemma smoothLinear {H E F : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set H} {f : H → E} (L : E →L[ℝ] F) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun t => L (f t)) s := by
  have hL : ContDiffOn ℝ ∞ (fun _ : H => L) s := contDiffOn_const
  exact hL.clm_apply hf

private lemma smoothFiber {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set H} {P : H → Period k} {f : H → Plane k}
    (hY : ContDiffOn ℝ ∞ (fun t => (P t).Y.toContinuousLinearMap) s)
    (hf : ContDiffOn ℝ ∞ f s) (v : Plane k) :
    ContDiffOn ℝ ∞ (fun t => fiberPair (P t) (f t) v) s := by
  have h1 := smoothLinear (ContinuousLinearMap.fst ℝ (Row k) (Row k)) hf
  have h2 := smoothLinear (ContinuousLinearMap.snd ℝ (Row k) (Row k)) hf
  exact (smoothLinear (pairFunctional v.1) (hY.clm_apply h1)).add
    (smoothLinear (pairFunctional v.2) (hY.clm_apply h2))

private lemma smooth_factor (B : Total k → VAut k) (hs : SmoothField B)
    (hi : ∀ x : Total k, PreservesMetric x.base (B x)) (U : Total k → FAut k)
    (hf : ∀ (x : Total k) (z : Vert k),
      (B x).symm z = canonical x.base (z.1,U x z.2)) : SmoothField U := by
  intro H _ _ s P q p hX hY hZ hq hp v
  let z : H → Total k := fun t => liftPoint (P t) (q t) (p t)
  have hl (u : Plane k) :
      ContDiffOn ℝ ∞ (fun t => fiberPair (P t) u (U (z t) v)) s := by
    have e : (fun t => fiberPair (P t) u (U (z t) v)) =
        (fun t => Real.sqrt 2 * fiberPair (P t) (B (z t) (0,u)).2 v) := by
      funext t
      exact lower_identity (hi (z t)) (hf (z t)) u v
    rw [e]
    have hw : ContDiffOn ℝ ∞ (fun t => (B (z t) (0,u)).2) s :=
      smoothLinear (ContinuousLinearMap.snd ℝ (Plane k) (Plane k))
        (hs s P q p hX hY hZ hq hp (0,u))
    have hc : ContDiffOn ℝ ∞ (fun _ : H => Real.sqrt 2) s := contDiffOn_const
    exact hc.mul (smoothFiber (P := P) hY hw v)
  have h1 : ContDiffOn ℝ ∞ (fun t => (P t).Y (U (z t) v).1) s := by
    rw [contDiffOn_pi]
    intro i
    have h := hl (unitRow i,0)
    simp only [fiber_eval_first] at h
    exact h
  have h2 : ContDiffOn ℝ ∞ (fun t => (P t).Y (U (z t) v).2) s := by
    rw [contDiffOn_pi]
    intro i
    have h := hl (0,unitRow i)
    simp only [fiber_eval_second] at h
    exact h
  have hd := (hZ.clm_apply h1).prodMk (hZ.clm_apply h2)
  change ContDiffOn ℝ ∞ (fun t =>
    ((P t).Y.symm ((P t).Y (U (z t) v).1),
     (P t).Y.symm ((P t).Y (U (z t) v).2))) s at hd
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hd
  exact hd

/-- Lemma 6.21. A smooth real twisting isometry satisfying the connection
identity has inverse β_can⁻¹ ∘ diag(id,U), with U a smooth unitary fiber
automorphism. The final equality spells out the paper's normalization
and its convention J_C = J_A J_B. -/
theorem inverseTwistFactorization (β : Total k → VAut k) (hs : SmoothField β)
    (hg : ∀ x : Total k, PreservesMetric x.base (β x))
    (hj : ∀ (x : Total k) (z : Vert k),
      β x (structureA x.base.Y.toLinearEquiv z) = structureB (β x z))
    (ht : ∀ x : Total k, ConnectionIdentity x (β x)) :
    ∃ U : Total k → FAut k,
      SmoothField U ∧
      (∀ (x : Total k) (u v : Plane k),
        metric x.base (0,U x u) (0,U x v) = metric x.base (0,u) (0,v)) ∧
      (∀ (x : Total k) (v : Plane k), U x (fiberJ v) = fiberJ (U x v)) ∧
      (∀ (x : Total k) (z : Vert k),
        (β x).symm z = inversePeriodTwist x.base.Y (z.1,U x z.2)) ∧
      (∀ (x : Total k) (z : Vert k),
        inversePeriodTwist x.base.Y z = Real.sqrt ((1 : ℝ) / 2) •
          (z - structureA x.base.Y.toLinearEquiv (structureB z))) := by
  let G : Total k → VAut k := fun x => gauge x.base (β x)
  have gi (x : Total k) : PreservesMetric x.base (G x) := gauge_metric (hg x)
  have gj (x : Total k) (v : Vert k) : G x (structureB v) = structureB (G x v) :=
    gauge_complex x.base (β x) (hj x) v
  have gn (x : Total k) (hp : x.p ≠ 0) (u : Plane k) : G x (u,0) = (u,0) :=
    fix_abelian_nonzero (G x) (gj x) x.p hp (gauge_higgs x (β x) (ht x)) u
  have gf (x : Total k) (u : Plane k) : G x (u,0) = (u,0) :=
    extend_zero β hs gn x u
  let U : Total k → FAut k := fun x => restrictFiber (gi x) (gf x)
  have hb (x : Total k) (z : Vert k) : G x z = (z.1,U x z.2) :=
    block_form (gi x) (gf x) z
  have factor (x : Total k) (z : Vert k) :
      (β x).symm z = canonical x.base (z.1,U x z.2) := by
    calc
      (β x).symm z = canonical x.base (G x z) := (factor_gauge x.base (β x) z).symm
      _ = canonical x.base (z.1,U x z.2) := by rw [hb x z]
  refine ⟨U, smooth_factor β hs hg U factor, ?_, ?_, ?_, ?_⟩
  · intro x u v
    have e := gi x (0,u) (0,v)
    rw [hb x (0,u), hb x (0,v)] at e
    exact e
  · intro x v
    have e := gj x (0,v)
    rw [hb x (structureB (0,v)), hb x (0,v)] at e
    exact congrArg Prod.snd e
  · intro x z
    exact (factor x z).trans (canonical_eq x.base (z.1,U x z.2))
  · intro x z
    rw [inversePeriodTwist, one_div, Real.sqrt_inv]

end NzLean.VariationNonabelianHodgeStructure.Lemma621

end
