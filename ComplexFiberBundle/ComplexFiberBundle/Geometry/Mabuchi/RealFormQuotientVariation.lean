import ComplexFiberBundle.Geometry.KahlerFibrations.FiberKahlerDescent
import ComplexFiberBundle.Geometry.HiggsBundles.AdmissibleFlatMorphism
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Proposition 5.27, source line 2212.
This module proves the tangent-coordinate and first-variation step of the
homogeneous-space geodesic argument. We use the faithful algebraic matrix
presentation and compact real form of Definition 5.20.

The homogeneous tangent space is constructed from first jets of lifts
through the identity. Equality of coset velocities is characterized by
lifts with equal derivatives. The exponential belongs to the given group
by a limit-of-powers argument and polynomial closedness. Differentiating
conjugation gives the infinitesimal adjoint action.
-/

noncomputable section

namespace NzLean.NonlinearHarmonicMetrics.RealFormQuotientVariation

open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter NormedSpace
open scoped Topology BigOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

private lemma derivZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} :
    HasDerivAt f v 0 ↔
      Tendsto (fun t : ℝ => t⁻¹ • (f t - f 0)) (𝓝[≠] 0) (𝓝 v) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]

private lemma linearDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) (hL : Continuous L)
    {f : ℝ → E} {v : E} (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => L (f t)) (L v) 0 := by
  rw [derivZero] at h ⊢
  simpa only [Function.comp_def, map_smul, map_sub] using
    (hL.tendsto v).comp h

private lemma rescaleDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {v : E} (r : ℝ)
    (h : HasDerivAt f v 0) :
    HasDerivAt (fun t : ℝ => f (t * r)) (r • v) 0 := by
  have hr : HasDerivAt (fun t : ℝ => t * r) r 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const r
  have hf : HasDerivAt f v ((fun t : ℝ => t * r) 0) := by
    simpa only [zero_mul] using h
  exact hf.scomp 0 hr

private lemma subspaceDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (f : ℝ → S) (v : S)
    (h : HasDerivAt (fun t => (f t : E)) (v : E) 0) :
    HasDerivAt f v 0 := by
  rw [derivZero] at h ⊢
  exact tendsto_subtype_rng.mpr h

private lemma finiteClosed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E) :
    IsClosed (S : Set E) :=
  S.isClosed_of_finiteDimensional

/-- The vector-space quotient of first jets by vertical velocities. -/
abbrev JetQuotient {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) := E ⧸ S

private lemma quotientZero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (v : E) : S.mkQ v = 0 ↔ v ∈ S := by
  change (Submodule.Quotient.mk v : E ⧸ S) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]

private lemma quotientDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    {c : ℝ → E} {v : E} (hc : HasDerivAt c v 0) (hv : S.mkQ v = 0) :
    HasDerivAt (fun t : ℝ => S.mkQ (c t)) (0 : E ⧸ S) (0 : ℝ) := by
  let _ : IsClosed (S : Set E) := finiteClosed S
  have hq := linearDeriv S.mkQ S.mkQ.continuous_of_finiteDimensional hc
  rw [hv] at hq
  exact hq

section PowerApproximation

variable {A : Type*} [NormedRing A]

private lemma leftGrowth (a y : A) {D : ℝ} (ha : 1 + ‖a - 1‖ ≤ D) :
    ‖a * y‖ ≤ D * ‖y‖ := by
  calc
    ‖a * y‖ = ‖y + (a - 1) * y‖ := by
      rw [sub_mul, one_mul, add_comm, sub_add_cancel]
    _ ≤ ‖y‖ + ‖a - 1‖ * ‖y‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    _ = (1 + ‖a - 1‖) * ‖y‖ := by rw [add_mul, one_mul]
    _ ≤ D * ‖y‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)

private lemma rightGrowth (a y : A) {D : ℝ} (ha : 1 + ‖a - 1‖ ≤ D) :
    ‖y * a‖ ≤ ‖y‖ * D := by
  calc
    ‖y * a‖ = ‖y + y * (a - 1)‖ := by
      rw [mul_sub, mul_one, add_comm, sub_add_cancel]
    _ ≤ ‖y‖ + ‖y‖ * ‖a - 1‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    _ = ‖y‖ * (1 + ‖a - 1‖) := by rw [mul_add, mul_one]
    _ ≤ ‖y‖ * D := mul_le_mul_of_nonneg_left ha (norm_nonneg _)

private lemma powerError (a b : A) (n : ℕ) {D : ℝ}
    (ha : 1 + ‖a - 1‖ ≤ D) (hb : 1 + ‖b - 1‖ ≤ D) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ * D ^ n := by
  have hD : 1 ≤ D := le_trans (le_add_of_nonneg_right (norm_nonneg _)) ha
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have aux (m : ℕ) : ‖a ^ m * (a - b)‖ ≤ D ^ m * ‖a - b‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' a, mul_assoc, pow_succ' D, mul_assoc]
      exact (leftGrowth a _ ha).trans (mul_le_mul_of_nonneg_left ih hD0)
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) =
        a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      abel
    rw [e]
    calc
      _ ≤ ‖a ^ n * (a - b)‖ + ‖(a ^ n - b ^ n) * b‖ := norm_add_le _ _
      _ ≤ D ^ n * ‖a - b‖ + ((n : ℝ) * ‖a - b‖ * D ^ n) * D :=
        add_le_add (aux n)
          ((rightGrowth b _ hb).trans (mul_le_mul_of_nonneg_right ih hD0))
      _ ≤ (D ^ n * ‖a - b‖) * D + ((n : ℝ) * ‖a - b‖ * D ^ n) * D :=
        add_le_add (le_mul_of_one_le_right
          (mul_nonneg (pow_nonneg hD0 n) (norm_nonneg _)) hD) le_rfl
      _ = (Nat.succ n : ℝ) * ‖a - b‖ * D ^ (n + 1) := by
        rw [Nat.cast_succ, pow_succ]
        ring

variable [NormedAlgebra ℝ A]

private lemma mulDeriv {f g : ℝ → A} {x y : A}
    (hf : HasDerivAt f x 0) (hg : HasDerivAt g y 0) :
    HasDerivAt (fun t => f t * g t) (x * g 0 + f 0 * y) 0 :=
  hf.mul hg

private lemma negativeConjugateDeriv (a b x : A) {f : ℝ → A}
    (hf : HasDerivAt f (-x) 0) :
    HasDerivAt (fun t => a * f t * b) (-(a * x * b)) 0 := by
  simpa only [mul_neg, neg_mul] using (hf.const_mul a).mul_const b

private lemma conjugationDeriv (x : A) {z : A} {f g : ℝ → A}
    (hf : HasDerivAt f z 0) (hg : HasDerivAt g (-z) 0)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) :
    HasDerivAt (fun t => f t * x * g t) (z * x - x * z) 0 := by
  simpa only [hf0, hg0, one_mul, mul_one, mul_neg, sub_eq_add_neg] using
    mulDeriv (hf.mul_const x) hg

private lemma reciprocalNatLimit :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn
    have ht : 1 / ε < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    have hn' : 0 < (n : ℝ) := (div_pos zero_lt_one hε).trans ht
    change dist (n : ℝ)⁻¹ (0 : ℝ) < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hn'), ← one_div,
      div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hε).mp ht
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (n : ℝ)⁻¹ ≠ 0
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')

private lemma scaledLimit {c : ℝ → A} {v : A}
    (h0 : c 0 = 1) (hd : HasDerivAt c v 0) :
    Tendsto (fun n : ℕ => (n : ℝ) • (c ((n : ℝ)⁻¹) - 1)) atTop (𝓝 v) := by
  simpa only [Function.comp_def, inv_inv, h0] using
    (derivZero.mp hd).comp reciprocalNatLimit

variable [CompleteSpace A]

private lemma expLine (v : A) :
    HasDerivAt (fun t : ℝ => exp (t • v)) v 0 := by
  simpa using hasDerivAt_exp_smul_const v (0 : ℝ)

/-- Initial values and derivatives of the two exponential blocks in the
ambient real normed algebra. -/
private lemma expLinePair (v : A) :
    exp ((0 : ℝ) • v) = 1 ∧
    HasDerivAt (fun t : ℝ => exp (t • v)) v 0 ∧
    HasDerivAt (fun t : ℝ => exp (-(t • v))) (-v) 0 := by
  refine ⟨by simp, expLine v, ?_⟩
  simpa only [smul_neg] using expLine (-v)

private lemma expConjugationDeriv (x z : A) :
    HasDerivAt (fun s : ℝ => exp ((-s) • z) * x * exp (-((-s) • z)))
      (-(z * x - x * z)) 0 := by
  have h := conjugationDeriv x (expLine z) (expLine (-z)) (by simp) (by simp)
  simpa only [mul_neg_one, smul_neg, neg_one_smul] using rescaleDeriv (-1) h

private lemma expLineAdd (v : A) (s t : ℝ) :
    exp ((s + t) • v) = exp (s • v) * exp (t • v) := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have : HasUniqueDiv A := .of_module_rat A
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl v).smul_left s).smul_right t)

private lemma expPower (v : A) (s : ℝ) (m : ℕ) :
    exp (s • v) ^ m = exp (((m : ℝ) * s) • v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]
    exact (expLineAdd v ((m : ℝ) * s) s).symm

/-- The exponential of a velocity is a limit of powers of points on
its defining curve. The estimate permits noncommuting operators. -/
private lemma powerLimit {c : ℝ → A} {v : A}
    (h0 : c 0 = 1) (hd : HasDerivAt c v 0) :
    Tendsto (fun n : ℕ => c ((n : ℝ)⁻¹) ^ n) atTop (𝓝 (exp v)) := by
  let a : ℕ → A := fun n => c ((n : ℝ)⁻¹)
  let b : ℕ → A := fun n => exp ((n : ℝ)⁻¹ • v)
  let C : ℝ := ‖v‖ + 1
  have ha : Tendsto (fun n : ℕ => (n : ℝ) • (a n - 1)) atTop (𝓝 v) :=
    scaledLimit h0 hd
  have hb : Tendsto (fun n : ℕ => (n : ℝ) • (b n - 1)) atTop (𝓝 v) :=
    scaledLimit (c := fun t : ℝ => exp (t • v)) (by simp) (expLine v)
  have hC : ‖v‖ < C := lt_add_of_pos_right _ zero_lt_one
  have herr : Tendsto (fun n : ℕ => (n : ℝ) • (a n - b n))
      atTop (𝓝 (0 : A)) := by
    have e (x y : A) : x - 1 - (y - 1) = x - y := by abel
    have hsub : Tendsto (fun n : ℕ =>
        (n : ℝ) • (a n - 1) - (n : ℝ) • (b n - 1)) atTop (𝓝 (v - v)) :=
      ha.sub hb
    simpa only [← smul_sub, e, sub_self] using hsub
  have hlim : Tendsto (fun n : ℕ => ‖(n : ℝ) • (a n - b n)‖ * Real.exp C)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_mul] using herr.norm.mul_const (Real.exp C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    ha.norm.eventually (gt_mem_nhds hC), hb.norm.eventually (gt_mem_nhds hC)]
    with n hn hna hnb
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have bound (u : A) (hu : ‖(n : ℝ) • (u - 1)‖ < C) :
      1 + ‖u - 1‖ ≤ Real.exp (C * (n : ℝ)⁻¹) := by
    rw [norm_smul, Real.norm_of_nonneg hn'.le] at hu
    have hdiv : ‖u - 1‖ ≤ C / (n : ℝ) :=
      (le_div_iff₀ hn').mpr (by rw [mul_comm]; exact hu.le)
    rw [← div_eq_mul_inv, add_comm]
    exact (add_le_add hdiv le_rfl).trans (Real.add_one_le_exp _)
  have he := powerError (a n) (b n) n (bound _ hna) (bound _ hnb)
  have hpow : b n ^ n = exp v := by
    dsimp only [b]
    rw [expPower, mul_inv_cancel₀ hn'.ne', one_smul]
  have hreal : Real.exp (C * (n : ℝ)⁻¹) ^ n = Real.exp C := by
    rw [← Real.exp_nat_mul, mul_left_comm, mul_inv_cancel₀ hn'.ne', mul_one]
  rw [hpow, hreal] at he
  rw [norm_smul, Real.norm_of_nonneg hn'.le]
  exact he

end PowerApproximation

/-- Complex endomorphisms with the operator norm. The type definition
keeps a coherent normed-ring structure for real differential calculus. -/
abbrev RawOp (n : ℕ) := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)

def Op (n : ℕ) := RawOp n

private abbrev rawRealAlgebra (n : ℕ) : NormedAlgebra ℝ (RawOp n) := by
  let alg : Algebra ℝ (RawOp n) := Algebra.ofModule
    (fun _ _ _ => ContinuousLinearMap.ext fun _ => rfl)
    (fun r x y => ContinuousLinearMap.ext fun v =>
      map_smul (x.restrictScalars ℝ) r (y v))
  exact { toAlgebra := alg, norm_smul_le := fun r x => (norm_smul r x).le }

instance opNormedRing (n : ℕ) : NormedRing (Op n) :=
  inferInstanceAs (NormedRing (RawOp n))

instance opRealAlgebra (n : ℕ) : NormedAlgebra ℝ (Op n) :=
  rawRealAlgebra n

instance opComplexSpace (n : ℕ) : NormedSpace ℂ (Op n) :=
  inferInstanceAs (NormedSpace ℂ (RawOp n))

instance opComplete (n : ℕ) : CompleteSpace (Op n) :=
  inferInstanceAs (CompleteSpace (RawOp n))

def operatorMap {n : ℕ} (x : Op n) : RawOp n := x

def ofOperatorMap {n : ℕ} (x : RawOp n) : Op n := x

private lemma op_ext {n : ℕ} {x y : Op n}
    (h : ∀ v : Fin n → ℂ, operatorMap x v = operatorMap y v) : x = y := by
  change operatorMap x = operatorMap y
  exact ContinuousLinearMap.ext h

instance opScalarTower (n : ℕ) : IsScalarTower ℝ ℂ (Op n) where
  smul_assoc r a x := by
    apply op_ext
    intro v
    change (r • a) • operatorMap x v = r • (a • operatorMap x v)
    exact smul_assoc r a (operatorMap x v)

/-- The faithful representation from the group's specified linear presentation. -/
def rep (G : ReductiveGroup) : G.Points →* Op G.n where
  toFun a := ofOperatorMap (n := G.n)
    ⟨a.val.val, a.val.val.continuous_of_finiteDimensional⟩
  map_one' := op_ext fun _ => rfl
  map_mul' _ _ := op_ext fun _ => rfl

theorem rep_injective (G : ReductiveGroup) : Function.Injective (rep G) := by
  intro a b h
  apply Subtype.ext
  apply Units.ext
  exact congrArg (fun x : Op G.n => (operatorMap x).toLinearMap) h

private def basisVector {n : ℕ} (j : Fin n) : Fin n → ℂ :=
  fun k => if k = j then 1 else 0

/-- The two blocks store the entries of a matrix and its inverse. -/
def entryTable (n : ℕ) : (Op n × Op n) →ₗ[ℂ] (Slot n → ℂ) where
  toFun p i := operatorMap (if i.1 then p.1 else p.2) (basisVector i.2.2) i.2.1
  map_add' := by
    intro a b
    funext i
    rcases i with ⟨flag, j, k⟩
    cases flag <;> rfl
  map_smul' := by
    intro r a
    funext i
    rcases i with ⟨flag, j, k⟩
    cases flag <;> rfl

private lemma entryTable_rep (G : ReductiveGroup) (a : G.Points) :
    entryTable G.n (rep G a, rep G (a⁻¹)) = G.coord a := by
  funext i
  rcases i with ⟨flag, j, k⟩
  cases flag <;> rfl

private def readLinear {n : ℕ} (flag : Bool) (u : Slot n → ℂ) :
    Module.End ℂ (Fin n → ℂ) where
  toFun v i := ∑ j : Fin n, v j * u (flag, i, j)
  map_add' := by
    intro v w
    funext i
    change (∑ j : Fin n, (v j + w j) * u (flag, i, j)) =
      (∑ j : Fin n, v j * u (flag, i, j)) + ∑ j : Fin n, w j * u (flag, i, j)
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    funext i
    change (∑ j : Fin n, (r * v j) * u (flag, i, j)) =
      r * ∑ j : Fin n, v j * u (flag, i, j)
    simp only [Finset.mul_sum, mul_assoc]

private def readBlock (n : ℕ) (flag : Bool) : (Slot n → ℂ) →ₗ[ℂ] Op n where
  toFun u := ofOperatorMap (n := n)
    ⟨readLinear flag u, (readLinear flag u).continuous_of_finiteDimensional⟩
  map_add' := by
    intro u w
    apply op_ext
    intro v
    funext i
    change (∑ j : Fin n, v j * (u (flag, i, j) + w (flag, i, j))) =
      (∑ j : Fin n, v j * u (flag, i, j)) + ∑ j : Fin n, v j * w (flag, i, j)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r u
    apply op_ext
    intro v
    funext i
    change (∑ j : Fin n, v j * (r * u (flag, i, j))) =
      r * ∑ j : Fin n, v j * u (flag, i, j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private lemma basisExpansion {n : ℕ} (v : Fin n → ℂ) :
    (∑ j : Fin n, v j • basisVector j) = v := by
  funext i
  simp [Finset.sum_apply, basisVector, Pi.smul_apply, smul_eq_mul, mul_ite]

private lemma recoverEntries {n : ℕ} (a : RawOp n) (v : Fin n → ℂ) (i : Fin n) :
    (∑ j : Fin n, v j * a (basisVector j) i) = a v i := by
  calc
    _ = a (∑ j : Fin n, v j • basisVector j) i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = _ := by rw [basisExpansion]

private lemma readTrue {n : ℕ} (a b : Op n) :
    readBlock n true (entryTable n (a, b)) = a := by
  apply op_ext
  intro v
  funext i
  exact recoverEntries (operatorMap a) v i

private lemma readFalse {n : ℕ} (a b : Op n) :
    readBlock n false (entryTable n (a, b)) = b := by
  apply op_ext
  intro v
  funext i
  exact recoverEntries (operatorMap b) v i

private lemma readDeriv {n : ℕ} (flag : Bool) {f : ℝ → Slot n → ℂ}
    {u : Slot n → ℂ} (h : HasDerivAt f u 0) :
    HasDerivAt (fun t => readBlock n flag (f t)) (readBlock n flag u) 0 := by
  have hL : Continuous (readBlock n flag) :=
    (readBlock n flag).continuous_of_finiteDimensional
  exact linearDeriv ((readBlock n flag).restrictScalars ℝ) hL h

/-- Differentiating inversion at the identity gives the second block −X. -/
def tangentSlots (n : ℕ) : Op n →ₗ[ℂ] (Slot n → ℂ) :=
  (entryTable n).comp ((LinearMap.id : Op n →ₗ[ℂ] Op n).prod
    (-(LinearMap.id : Op n →ₗ[ℂ] Op n)))

private lemma tangentSlots_injective (n : ℕ) : Function.Injective (tangentSlots n) := by
  intro x y e
  have h := congrArg (readBlock n true) e
  change readBlock n true (entryTable n (x, -x)) =
    readBlock n true (entryTable n (y, -y)) at h
  simpa only [readTrue] using h

/-- The coordinate injection proves finite dimensionality over ℂ, hence ℝ. -/
instance opFinite (n : ℕ) : FiniteDimensional ℝ (Op n) := by
  let _ : FiniteDimensional ℂ (Op n) :=
    FiniteDimensional.of_injective (tangentSlots n) (tangentSlots_injective n)
  exact FiniteDimensional.trans ℝ ℂ (Op n)

/-- A based velocity in the two blocks of the faithful representation. -/
def HasVelocity (G : ReductiveGroup) (c : ℝ → G.Points) (x : Op G.n) : Prop :=
  c 0 = 1 ∧ HasDerivAt (fun t => rep G (c t)) x 0 ∧
    HasDerivAt (fun t => rep G ((c t)⁻¹)) (-x) 0

private lemma velocity_coordinates {G : ReductiveGroup} {c : ℝ → G.Points}
    {x : Op G.n} (h : HasVelocity G c x) :
    HasDerivAt (fun t => G.coord (c t)) (tangentSlots G.n x) 0 := by
  obtain ⟨_, hf, hi⟩ := h
  have hp : HasDerivAt (fun t => (rep G (c t), rep G ((c t)⁻¹))) (x, -x) 0 := by
    rw [derivZero] at hf hi ⊢
    exact hf.prodMk_nhds hi
  let L := (entryTable G.n).restrictScalars ℝ
  have ht := linearDeriv L L.continuous_of_finiteDimensional hp
  change HasDerivAt (fun t => entryTable G.n (rep G (c t), rep G ((c t)⁻¹)))
    (tangentSlots G.n x) 0 at ht
  simpa only [entryTable_rep] using ht

private lemma velocity_of_coordinates {G : ReductiveGroup} {c : ℝ → G.Points}
    {u : Slot G.n → ℂ} (hc : c 0 = 1)
    (h : HasDerivAt (fun t => G.coord (c t)) u 0) :
    HasVelocity G c (readBlock G.n true u) := by
  have hf := readDeriv true h
  have hi := readDeriv false h
  simp only [← entryTable_rep, readTrue] at hf
  simp only [← entryTable_rep, readFalse] at hi
  have hp : HasDerivAt (fun t => rep G (c t) * rep G ((c t)⁻¹))
      (readBlock G.n true u * rep G ((c 0)⁻¹) +
        rep G (c 0) * readBlock G.n false u) 0 := mulDeriv hf hi
  have e : (fun t => rep G (c t) * rep G ((c t)⁻¹)) =
      fun _ : ℝ => (1 : Op G.n) := by
    funext t
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [e, hc, inv_one, map_one, mul_one, one_mul] at hp
  have hs : readBlock G.n true u + readBlock G.n false u = 0 :=
    hp.unique (hasDerivAt_const _ _)
  have hn : readBlock G.n false u = -readBlock G.n true u := by
    calc
      _ = -readBlock G.n true u +
          (readBlock G.n true u + readBlock G.n false u) := by abel
      _ = _ := by rw [hs, add_zero]
  rw [hn] at hi
  exact ⟨hc, hf, hi⟩

private lemma velocity_mul {G : ReductiveGroup} {c d : ℝ → G.Points}
    {x y : Op G.n} (hc : HasVelocity G c x) (hd : HasVelocity G d y) :
    HasVelocity G (fun t => c t * d t) (x + y) := by
  obtain ⟨hc0, hf, hi⟩ := hc
  obtain ⟨hd0, hg, hj⟩ := hd
  have hn : -(x + y) = -y + -x := by abel
  refine ⟨by simp [hc0, hd0], ?_, ?_⟩
  · have h := mulDeriv hf hg
    simp only [map_mul, hc0, hd0, map_one, one_mul, mul_one] at h ⊢
    exact h
  · have h := mulDeriv hj hi
    simp only [mul_inv_rev, map_mul, hc0, hd0, inv_one, map_one,
      one_mul, mul_one, hn] at h ⊢
    exact h

private lemma velocity_inv {G : ReductiveGroup} {c : ℝ → G.Points}
    {x : Op G.n} (h : HasVelocity G c x) :
    HasVelocity G (fun t => (c t)⁻¹) (-x) := by
  obtain ⟨hc, hf, hi⟩ := h
  exact ⟨by simp [hc], hi, by simpa only [inv_inv, neg_neg] using hf⟩

/-- The real Lie algebra of a subgroup, realized by velocities of its curves. -/
def lie (G : ReductiveGroup) (H : Subgroup G.Points) : Submodule ℝ (Op G.n) where
  carrier := {x | ∃ c : ℝ → G.Points, HasVelocity G c x ∧ ∀ t, c t ∈ H}
  zero_mem' := by
    refine ⟨fun _ => 1, ⟨rfl, ?_, ?_⟩, fun _ => H.one_mem⟩
    · simp only [map_one]
      exact hasDerivAt_const _ _
    · simp only [inv_one, map_one, neg_zero]
      exact hasDerivAt_const _ _
  add_mem' := by
    rintro x y ⟨c, hc, hcm⟩ ⟨d, hd, hdm⟩
    exact ⟨fun t => c t * d t, velocity_mul hc hd,
      fun t => H.mul_mem (hcm t) (hdm t)⟩
  smul_mem' := by
    rintro r x ⟨c, ⟨hc, hf, hi⟩, hm⟩
    refine ⟨fun t => c (t * r), ⟨?_, ?_, ?_⟩, fun t => hm _⟩
    · simpa only [zero_mul] using hc
    · exact rescaleDeriv r hf
    · simpa only [smul_neg] using rescaleDeriv r hi

/-- Agreement with the tangent predicate of Definition 5.20. -/
theorem tangent_description (G : ReductiveGroup) (H : Subgroup G.Points)
    (u : Slot G.n → ℂ) :
    G.Tangent (H : Set G.Points) u ↔ ∃ x ∈ lie G H, tangentSlots G.n x = u := by
  constructor
  · rintro ⟨c, hc, hm, hd⟩
    have hv := velocity_of_coordinates (G := G) (c := c) hc hd
    exact ⟨_, ⟨c, hv, hm⟩, (velocity_coordinates hv).unique hd⟩
  · rintro ⟨x, ⟨c, hc, hm⟩, rfl⟩
    exact ⟨c, hc.1, hm, velocity_coordinates hc⟩

private lemma mem_lie_iff (G : ReductiveGroup) (H : Subgroup G.Points)
    (x : Op G.n) :
    x ∈ lie G H ↔ G.Tangent (H : Set G.Points) (tangentSlots G.n x) := by
  rw [tangent_description]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    rw [← tangentSlots_injective G.n he]
    exact hy

abbrev LieG (G : ReductiveGroup) := ↥(lie G ⊤)

private lemma lie_le_all (G : ReductiveGroup) (H : Subgroup G.Points) :
    lie G H ≤ lie G ⊤ := by
  rintro x ⟨c, hc, _⟩
  exact ⟨c, hc, fun _ => by simp⟩

/-- The actual left coset projection. -/
def coset (G : ReductiveGroup) (K : Subgroup G.Points) (a : G.Points) :
    G.Points ⧸ K := QuotientGroup.mk a

private lemma coset_eq_iff (G : ReductiveGroup) (K : Subgroup G.Points)
    (a b : G.Points) : coset G K a = coset G K b ↔ a⁻¹ * b ∈ K := by
  unfold coset
  rw [QuotientGroup.eq]

/-- A lift through the identity with a prescribed first derivative. -/
def Lifted (G : ReductiveGroup) (K : Subgroup G.Points)
    (γ : ℝ → G.Points ⧸ K) (v : LieG G) : Prop :=
  ∃ c : ℝ → G.Points, HasVelocity G c v.val ∧ ∀ t, coset G K (c t) = γ t

private lemma constantLift_iff (G : ReductiveGroup) (K : Subgroup G.Points)
    (v : LieG G) :
    Lifted G K (fun _ => coset G K 1) v ↔ v.val ∈ lie G K := by
  constructor
  · rintro ⟨c, hc, hm⟩
    refine ⟨c, hc, fun t => ?_⟩
    simpa using (coset_eq_iff G K 1 (c t)).mp (hm t).symm
  · rintro ⟨c, hc, hm⟩
    refine ⟨c, hc, fun t => ?_⟩
    symm
    apply (coset_eq_iff G K 1 (c t)).mpr
    simpa using hm t

/-- Vertical velocities are realized by lifts of the stationary coset path. -/
def vertical (G : ReductiveGroup) (K : Subgroup G.Points) :
    Submodule ℝ (LieG G) where
  carrier := {v | Lifted G K (fun _ => coset G K 1) v}
  zero_mem' := (constantLift_iff G K 0).mpr (lie G K).zero_mem
  add_mem' := by
    intro x y hx hy
    exact (constantLift_iff G K (x + y)).mpr ((lie G K).add_mem
      ((constantLift_iff G K x).mp hx) ((constantLift_iff G K y).mp hy))
  smul_mem' := by
    intro r x hx
    exact (constantLift_iff G K (r • x)).mpr
      ((lie G K).smul_mem r ((constantLift_iff G K x).mp hx))

/-- The homogeneous tangent space at the identity coset, in lifted jets. -/
abbrev TangentOrigin (G : ReductiveGroup) (K : Subgroup G.Points) :=
  JetQuotient (vertical G K)

instance verticalClosed (G : ReductiveGroup) (K : Subgroup G.Points) :
    IsClosed ((vertical G K) : Set (LieG G)) :=
  finiteClosed (vertical G K)

/-- The differential of the coset projection on lifted first jets. -/
def dPi (G : ReductiveGroup) (K : Subgroup G.Points) :
    LieG G →ₗ[ℝ] TangentOrigin G K := (vertical G K).mkQ

theorem dPi_surjective (G : ReductiveGroup) (K : Subgroup G.Points) :
    Function.Surjective (dPi G K) := (vertical G K).mkQ_surjective

theorem dPi_eq_zero (G : ReductiveGroup) (K : Subgroup G.Points) (v : LieG G) :
    dPi G K v = 0 ↔ v.val ∈ lie G K := by
  change (vertical G K).mkQ v = 0 ↔ _
  rw [quotientZero]
  exact constantLift_iff G K v

/-- Multiplication on the right by a moving element of K changes the
lift velocity by any prescribed vertical vector. -/
private lemma moveLift (G : ReductiveGroup) (K : Subgroup G.Points)
    (γ : ℝ → G.Points ⧸ K) (v w : LieG G)
    (hv : Lifted G K γ v) (h : w.val - v.val ∈ lie G K) :
    Lifted G K γ w := by
  obtain ⟨d, hd, hdm⟩ := h
  obtain ⟨c, hc, hcp⟩ := hv
  have hcd := velocity_mul hc hd
  rw [add_comm, sub_add_cancel] at hcd
  refine ⟨fun t => c t * d t, hcd, ?_⟩
  intro t
  rw [← hcp t]
  symm
  rw [coset_eq_iff, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hdm t

/-- Projected first jets agree exactly when one coset path has lifts
with both specified velocities. -/
theorem sameJet_iff_commonLift (G : ReductiveGroup) (K : Subgroup G.Points)
    (v w : LieG G) :
    dPi G K v = dPi G K w ↔
      ∃ γ : ℝ → G.Points ⧸ K, Lifted G K γ v ∧ Lifted G K γ w := by
  have he : dPi G K v = dPi G K w ↔ w.val - v.val ∈ lie G K := by
    calc
      _ ↔ dPi G K (w - v) = 0 := by rw [map_sub, sub_eq_zero, eq_comm]
      _ ↔ _ := dPi_eq_zero G K (w - v)
  rw [he]
  constructor
  · intro h
    obtain ⟨c, hc, _⟩ := v.property
    let γ : ℝ → G.Points ⧸ K := fun t => coset G K (c t)
    have hv : Lifted G K γ v := ⟨c, hc, fun _ => rfl⟩
    exact ⟨γ, hv, moveLift G K γ v w hv h⟩
  · rintro ⟨γ, ⟨c, hc, hcp⟩, ⟨d, hd, hdp⟩⟩
    have hcd := velocity_mul (velocity_inv hc) hd
    rw [add_comm, ← sub_eq_add_neg] at hcd
    exact ⟨fun t => (c t)⁻¹ * d t, hcd, fun t =>
      (coset_eq_iff G K (c t) (d t)).mp ((hcp t).trans (hdp t).symm)⟩

def HasCosetVelocity (G : ReductiveGroup) (K : Subgroup G.Points)
    (γ : ℝ → G.Points ⧸ K) (u : TangentOrigin G K) : Prop :=
  ∃ v : LieG G, Lifted G K γ v ∧ dPi G K v = u

/-- The quotient of lifted jets identifies precisely those coset curves
that have lifts with the same derivative through the identity. -/
theorem sameCosetVelocity_iff (G : ReductiveGroup) (K : Subgroup G.Points)
    (γ δ : ℝ → G.Points ⧸ K) (u w : TangentOrigin G K)
    (hu : HasCosetVelocity G K γ u) (hw : HasCosetVelocity G K δ w) :
    u = w ↔ ∃ v : LieG G, Lifted G K γ v ∧ Lifted G K δ v := by
  obtain ⟨x, hx, ex⟩ := hu
  obtain ⟨y, hy, ey⟩ := hw
  constructor
  · intro e
    have hq : dPi G K (y - x) = 0 := by
      rw [map_sub, ex, ey, e, sub_self]
    have hv : y.val - x.val ∈ lie G K := (dPi_eq_zero G K (y - x)).mp hq
    exact ⟨y, moveLift G K γ x y hx hv, hy⟩
  · rintro ⟨v, hv, hv'⟩
    have hxv : dPi G K x = dPi G K v :=
      (sameJet_iff_commonLift G K x v).mpr ⟨γ, hx, hv⟩
    have hvy : dPi G K v = dPi G K y :=
      (sameJet_iff_commonLift G K v y).mpr ⟨δ, hv', hy⟩
    exact ex.symm.trans (hxv.trans (hvy.trans ey))

/-- The velocity of every projected based path is uniquely its image under Q. -/
theorem projection_velocity (G : ReductiveGroup) (K : Subgroup G.Points)
    (c : ℝ → G.Points) (v : LieG G) (hc : HasVelocity G c v.val)
    (u : TangentOrigin G K) :
    HasCosetVelocity G K (fun t => coset G K (c t)) u ↔ dPi G K v = u := by
  constructor
  · rintro ⟨w, hw, e⟩
    have he : dPi G K v = dPi G K w :=
      (sameJet_iff_commonLift G K v w).mpr
        ⟨fun t => coset G K (c t), ⟨c, hc, fun _ => rfl⟩, hw⟩
    exact he.trans e
  · intro he
    exact ⟨v, ⟨c, hc, fun _ => rfl⟩, he⟩

/- Closedness of the faithful presentation supplies the group exponential. -/

private lemma polynomialContinuous {n : ℕ} (P : MvPolynomial (Slot n) ℂ) :
    Continuous (fun z : Slot n → ℂ => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private lemma closed_rep_limit (G : ReductiveGroup) (g : ℕ → G.Points)
    (a b : Op G.n) (ha : Tendsto (fun n => rep G (g n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => rep G ((g n)⁻¹)) atTop (𝓝 b)) :
    ∃ u : G.Points, rep G u = a ∧ rep G (u⁻¹) = b := by
  have hab : a * b = 1 := by
    have h : Tendsto (fun n => rep G (g n) * rep G ((g n)⁻¹))
        atTop (𝓝 (a * b)) := ha.mul hb
    simp only [← map_mul, mul_inv_cancel, map_one] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hba : b * a = 1 := by
    have h : Tendsto (fun n => rep G ((g n)⁻¹) * rep G (g n))
        atTop (𝓝 (b * a)) := hb.mul ha
    simp only [← map_mul, inv_mul_cancel, map_one] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let w : LinearUnits G.n :=
    ⟨(operatorMap a).toLinearMap, (operatorMap b).toLinearMap,
      congrArg (fun T : Op G.n => (operatorMap T).toLinearMap) hab,
      congrArg (fun T : Op G.n => (operatorMap T).toLinearMap) hba⟩
  have hw : entries w = entryTable G.n (a, b) := by
    funext i
    rcases i with ⟨flag, j, k⟩
    cases flag <;> rfl
  have ht : Tendsto (fun n => G.coord (g n)) atTop (𝓝 (entries w)) := by
    have hc : Continuous (entryTable G.n) :=
      ((entryTable G.n).restrictScalars ℝ).continuous_of_finiteDimensional
    have h := (hc.tendsto (a, b)).comp (ha.prodMk_nhds hb)
    rw [hw]
    simpa only [Function.comp_def, entryTable_rep] using h
  have hw' : w ∈ zarClosure (G.subgroup : Set (LinearUnits G.n)) := by
    intro P hP
    have hm : Tendsto (fun n => MvPolynomial.eval (G.coord (g n)) P)
        atTop (𝓝 (MvPolynomial.eval (entries w) P)) :=
      ((polynomialContinuous P).tendsto (entries w)).comp ht
    have e : (fun n => MvPolynomial.eval (G.coord (g n)) P) =
        fun _ : ℕ => (0 : ℂ) := funext fun n => hP (g n).val (g n).property
    rw [e] at hm
    exact tendsto_nhds_unique hm tendsto_const_nhds
  rw [G.closed] at hw'
  exact ⟨⟨w, hw'⟩, op_ext fun _ => rfl, op_ext fun _ => rfl⟩

private lemma exponential_exists (G : ReductiveGroup) (x : LieG G) :
    ∃ a : G.Points, rep G a = exp x.val ∧ rep G (a⁻¹) = exp (-x.val) := by
  obtain ⟨c, ⟨hc, hf, hi⟩, _⟩ := x.property
  let g : ℕ → G.Points := fun n => c ((n : ℝ)⁻¹) ^ n
  refine closed_rep_limit G g _ _ ?_ ?_
  · have h := powerLimit (c := fun t => rep G (c t)) (by simp [hc]) hf
    simpa only [g, map_pow] using h
  · have h := powerLimit (c := fun t => rep G ((c t)⁻¹)) (by simp [hc]) hi
    simpa only [g, ← map_pow, inv_pow] using h

/-- The group exponential in the faithful matrix representation. -/
def groupExp (G : ReductiveGroup) (x : LieG G) : G.Points :=
  Classical.choose (exponential_exists G x)

theorem groupExp_spec (G : ReductiveGroup) (x : LieG G) :
    rep G (groupExp G x) = exp x.val ∧
      rep G ((groupExp G x)⁻¹) = exp (-x.val) :=
  Classical.choose_spec (exponential_exists G x)

/-- The exponential on each real line is a one-parameter subgroup. -/
theorem groupExp_line_add (G : ReductiveGroup) (v : LieG G) (s t : ℝ) :
    groupExp G ((s + t) • v) = groupExp G (s • v) * groupExp G (t • v) := by
  have h (r : ℝ) : rep G (groupExp G (r • v)) = exp (r • v.val) :=
    (groupExp_spec G (r • v)).1
  apply rep_injective G
  simp only [map_mul, h]
  exact expLineAdd v.val s t

/-- Its initial velocity is the specified Lie algebra element. -/
theorem groupExp_velocity (G : ReductiveGroup) (v : LieG G) :
    HasVelocity G (fun s : ℝ => groupExp G (s • v)) v.val := by
  have hf (s : ℝ) : rep G (groupExp G (s • v)) = exp (s • v.val) :=
    (groupExp_spec G (s • v)).1
  have hi (s : ℝ) : rep G ((groupExp G (s • v))⁻¹) = exp (-(s • v.val)) :=
    (groupExp_spec G (s • v)).2
  obtain ⟨h0, hd, hinv⟩ := expLinePair v.val
  refine ⟨?_, ?_, ?_⟩
  · apply rep_injective G
    exact ((hf 0).trans h0).trans (map_one (rep G)).symm
  · simp only [hf]
    exact hd
  · simp only [hi]
    exact hinv

/-- Every tangent class is realized by an actual projected exponential
curve through the identity coset, with unique projected velocity. -/
theorem tangent_realized (G : ReductiveGroup) (K : Subgroup G.Points)
    (u : TangentOrigin G K) :
    ∃ v : LieG G, ∀ w : TangentOrigin G K,
      HasCosetVelocity G K (fun s : ℝ => coset G K (groupExp G (s • v))) w ↔
        u = w := by
  obtain ⟨v, rfl⟩ := dPi_surjective G K u
  exact ⟨v, fun w => projection_velocity G K (fun s : ℝ => groupExp G (s • v))
    v (groupExp_velocity G v) w⟩

/- The adjoint action is obtained by differentiating conjugation. -/

private lemma conjugate_velocity {G : ReductiveGroup} (a : G.Points)
    {c : ℝ → G.Points} {x : Op G.n} (h : HasVelocity G c x) :
    HasVelocity G (fun t => a * c t * a⁻¹) (rep G a * x * rep G (a⁻¹)) := by
  obtain ⟨hc, hf, hi⟩ := h
  have einv (t : ℝ) : (a * c t * a⁻¹)⁻¹ = a * (c t)⁻¹ * a⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · simp [hc]
  · simp only [map_mul]
    exact (hf.const_mul (rep G a)).mul_const (rep G (a⁻¹))
  · simp only [einv, map_mul]
    exact negativeConjugateDeriv (rep G a) (rep G (a⁻¹)) x hi

private lemma conjugate_mem (G : ReductiveGroup) (H : Subgroup G.Points)
    (a : G.Points) (ha : a ∈ H) {x : Op G.n} (hx : x ∈ lie G H) :
    rep G a * x * rep G (a⁻¹) ∈ lie G H := by
  obtain ⟨c, hc, hm⟩ := hx
  exact ⟨fun t => a * c t * a⁻¹, conjugate_velocity a hc,
    fun t => H.mul_mem (H.mul_mem ha (hm t)) (H.inv_mem ha)⟩

def adjoint (G : ReductiveGroup) (a : G.Points) (x : LieG G) : LieG G :=
  ⟨rep G a * x.val * rep G (a⁻¹),
    conjugate_mem G ⊤ a (by simp) x.property⟩

/-- Closure of the subgroup velocity space under the matrix Lie bracket,
proved by differentiating conjugation along a based subgroup curve. -/
private lemma bracket_mem (G : ReductiveGroup) (H : Subgroup G.Points)
    {x z : Op G.n} (hx : x ∈ lie G H) (hz : z ∈ lie G H) :
    z * x - x * z ∈ lie G H := by
  obtain ⟨c, ⟨hc, hf, hi⟩, hm⟩ := hz
  let f : ℝ → Op G.n := fun t => rep G (c t) * x * rep G ((c t)⁻¹)
  have hd : HasDerivAt f (z * x - x * z) 0 :=
    conjugationDeriv x hf hi (by simp [hc]) (by simp [hc])
  have hmem (t : ℝ) : f t ∈ lie G H := conjugate_mem G H (c t) (hm t) hx
  have hclosed : IsClosed ((lie G H) : Set (Op G.n)) := finiteClosed (lie G H)
  apply hclosed.mem_of_tendsto (derivZero.mp hd)
  exact Eventually.of_forall fun t =>
    (lie G H).smul_mem _ ((lie G H).sub_mem (hmem t) (hmem 0))

/-- The sign in the infinitesimal adjoint action comes from exp(−sZ). -/
private lemma adjoint_derivative (G : ReductiveGroup) (x z : LieG G) :
    HasDerivAt (fun s : ℝ => (adjoint G (groupExp G ((-s) • z)) x).val)
      (-(z.val * x.val - x.val * z.val)) 0 := by
  have he (v : LieG G) : rep G (groupExp G v) = exp v.val :=
    (groupExp_spec G v).1
  have hi (v : LieG G) : rep G ((groupExp G v)⁻¹) = exp (-v.val) :=
    (groupExp_spec G v).2
  change HasDerivAt (fun s : ℝ =>
    rep G (groupExp G ((-s) • z)) * x.val * rep G ((groupExp G ((-s) • z))⁻¹)) _ 0
  simp only [he, hi]
  exact expConjugationDeriv x.val z.val

/- The real form gives the complementary subspace and the bracket sign. -/

def timesI (n : ℕ) : Op n →ₗ[ℝ] Op n where
  toFun x := Complex.I • x
  map_add' x y := smul_add Complex.I x y
  map_smul' r x := by
    apply op_ext
    intro v
    exact (smul_comm r Complex.I (operatorMap x v)).symm

/-- The real subspace 𝔭 = i𝔨. -/
def imaginary (G : ReductiveGroup) (K : Subgroup G.Points) :
    Submodule ℝ (Op G.n) := (lie G K).map (timesI G.n)

private lemma realFormSplit (G : ReductiveGroup) (K : Subgroup G.Points)
    (hK : G.CompactRealForm (K : Set G.Points)) (v : Op G.n) :
    v ∈ lie G ⊤ ↔ ∃ x y : Op G.n,
      x ∈ lie G K ∧ y ∈ lie G K ∧ v = x + Complex.I • y := by
  have ht : v ∈ lie G ⊤ ↔ G.Tangent Set.univ (tangentSlots G.n v) :=
    mem_lie_iff G ⊤ v
  rw [ht, hK.2.1]
  constructor
  · rintro ⟨u, w, hu, hw, he⟩
    obtain ⟨x, hx, ex⟩ := (tangent_description G K u).mp hu
    obtain ⟨y, hy, ey⟩ := (tangent_description G K w).mp hw
    refine ⟨x, y, hx, hy, tangentSlots_injective G.n ?_⟩
    rw [map_add, map_smul, ex, ey]
    exact he
  · rintro ⟨x, y, hx, hy, he⟩
    refine ⟨tangentSlots G.n x, tangentSlots G.n y,
      (mem_lie_iff G K x).mp hx, (mem_lie_iff G K y).mp hy, ?_⟩
    rw [he, map_add, map_smul]

private lemma realFormDirect (G : ReductiveGroup) (K : Subgroup G.Points)
    (hK : G.CompactRealForm (K : Set G.Points)) {x : Op G.n}
    (hx : x ∈ lie G K) (hi : Complex.I • x ∈ lie G K) : x = 0 := by
  apply tangentSlots_injective G.n
  rw [map_zero]
  apply hK.2.2
  · exact (mem_lie_iff G K x).mp hx
  · simpa only [map_smul] using (mem_lie_iff G K (Complex.I • x)).mp hi

private lemma imaginary_le (G : ReductiveGroup) (K : Subgroup G.Points)
    (hK : G.CompactRealForm (K : Set G.Points)) :
    imaginary G K ≤ lie G ⊤ := by
  rintro v ⟨x, hx, rfl⟩
  exact (realFormSplit G K hK (Complex.I • x)).mpr
    ⟨0, x, (lie G K).zero_mem, hx, (zero_add _).symm⟩

def includeImaginary (G : ReductiveGroup) (K : Subgroup G.Points)
    (hK : G.CompactRealForm (K : Set G.Points)) :
    imaginary G K →ₗ[ℝ] LieG G := Submodule.inclusion (imaginary_le G K hK)

/-- Complex bilinearity of operator multiplication, evaluated on vectors. -/
private lemma imaginaryProduct {n : ℕ} (x y : Op n) :
    (Complex.I • x) * (Complex.I • y) = -(x * y) := by
  apply op_ext
  intro v
  change Complex.I • operatorMap x (Complex.I • operatorMap y v) =
    -(operatorMap x (operatorMap y v))
  rw [map_smul]
  funext i
  change Complex.I * (Complex.I * operatorMap x (operatorMap y v) i) =
    -(operatorMap x (operatorMap y v) i)
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- For X = iξ and Z = iζ the commutator is −[ζ,ξ], hence belongs to 𝔨. -/
private lemma imaginaryBracket (G : ReductiveGroup) (K : Subgroup G.Points)
    (X Z : imaginary G K) : Z.val * X.val - X.val * Z.val ∈ lie G K := by
  obtain ⟨x, hx, ex⟩ := X.property
  obtain ⟨z, hz, ez⟩ := Z.property
  change Complex.I • x = X.val at ex
  change Complex.I • z = Z.val at ez
  rw [← ex, ← ez]
  simp only [imaginaryProduct]
  have e : -(z * x) - -(x * z) = -(z * x - x * z) := by abel
  rw [e]
  exact (lie G K).neg_mem (bracket_mem G K hx hz)

private lemma coordinate_bijective (G : ReductiveGroup) (K : Subgroup G.Points)
    (hK : G.CompactRealForm (K : Set G.Points)) :
    Function.Bijective ((dPi G K).comp (includeImaginary G K hK)) := by
  let f : imaginary G K →ₗ[ℝ] TangentOrigin G K :=
    (dPi G K).comp (includeImaginary G K hK)
  change Function.Bijective f
  constructor
  · intro X Y h
    have hz : f (X - Y) = 0 := by rw [map_sub, h, sub_self]
    have hv : (X - Y).val ∈ lie G K :=
      (dPi_eq_zero G K (includeImaginary G K hK (X - Y))).mp hz
    obtain ⟨u, hu, eu⟩ := (X - Y).property
    change Complex.I • u = (X - Y).val at eu
    have hui : Complex.I • u ∈ lie G K := by
      rw [eu]
      exact hv
    have hu0 := realFormDirect G K hK hu hui
    apply sub_eq_zero.mp
    apply Subtype.ext
    change (X - Y).val = (0 : Op G.n)
    rw [← eu, hu0, smul_zero]
  · intro t
    obtain ⟨v, hv⟩ := dPi_surjective G K t
    obtain ⟨x, y, hx, hy, he⟩ := (realFormSplit G K hK v.val).mp v.property
    let Y : imaginary G K := ⟨Complex.I • y, ⟨y, hy, rfl⟩⟩
    refine ⟨Y, ?_⟩
    rw [← hv]
    change dPi G K (includeImaginary G K hK Y) = dPi G K v
    symm
    rw [← sub_eq_zero, ← map_sub, dPi_eq_zero]
    change v.val - Complex.I • y ∈ lie G K
    rw [he, add_sub_cancel_right]
    exact hx

private lemma projected_variation (G : ReductiveGroup) (K : Subgroup G.Points)
    (hK : G.CompactRealForm (K : Set G.Points)) (X Z : imaginary G K) :
    HasDerivAt (fun s : ℝ => dPi G K
      (adjoint G (groupExp G ((-s) • includeImaginary G K hK Z))
        (includeImaginary G K hK X))) (0 : TangentOrigin G K) (0 : ℝ) := by
  let x := includeImaginary G K hK X
  let z := includeImaginary G K hK Z
  let b : Op G.n := -(z.val * x.val - x.val * z.val)
  have hb : b ∈ lie G K := (lie G K).neg_mem (imaginaryBracket G K X Z)
  let B : LieG G := ⟨b, lie_le_all G K hb⟩
  let c : ℝ → LieG G := fun s => adjoint G (groupExp G ((-s) • z)) x
  have hc : HasDerivAt c B (0 : ℝ) :=
    subspaceDeriv (lie G ⊤) c B (adjoint_derivative G x z)
  have hB : (vertical G K).mkQ B = 0 := (dPi_eq_zero G K B).mpr hb
  have hq := quotientDeriv (vertical G K) (c := c) (v := B) hc hB
  exact hq

/-- Real-form tangent coordinates and vanishing first variation of the
projected adjoint action in the proof of Proposition 5.27.
The equivalence agrees pointwise with the restriction of Q to i𝔨.
The second assertion differentiates in the real homogeneous tangent space
at the identity coset. Connectedness is retained from the statement,
although the calculation itself is local. -/
theorem tangentCoordinatesAndAdjointVariation
    (G : ReductiveGroup) (_connected : IsConnected (Set.range G.coord))
    (K : Subgroup G.Points) (hK : G.CompactRealForm (K : Set G.Points)) :
    (∃ e : (imaginary G K) ≃ₗ[ℝ] TangentOrigin G K,
      ∀ X : imaginary G K, e X = dPi G K (includeImaginary G K hK X)) ∧
    ∀ X Z : imaginary G K,
      HasDerivAt (fun s : ℝ => dPi G K
        (adjoint G (groupExp G ((-s) • includeImaginary G K hK Z))
          (includeImaginary G K hK X))) (0 : TangentOrigin G K) (0 : ℝ) := by
  constructor
  · exact ⟨LinearEquiv.ofBijective
      ((dPi G K).comp (includeImaginary G K hK)) (coordinate_bijective G K hK),
      fun _ => rfl⟩
  · exact projected_variation G K hK

end NzLean.NonlinearHarmonicMetrics.RealFormQuotientVariation

end
