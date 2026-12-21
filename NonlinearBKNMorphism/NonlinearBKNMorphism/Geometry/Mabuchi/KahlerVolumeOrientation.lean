import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

noncomputable section

open Metric
open scoped BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
  (Coord Bilinear axis volumeCoefficient)

namespace ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- Li–Sheng, arXiv:2602.13838v3, §5. The volume used in the
   potential pairing is ωⁿ/n!. We verify strict positivity with the
   project's ordering of the real and imaginary coordinate axes.
   A Gram expansion expresses its numerator as a sum of real
   determinants of complex-linear maps. -/

private abbrev Slot (n : ℕ) := Fin n × Bool

variable {n : ℕ}

private def pairedRow (r : Slot n → ℝ) (p : Slot n) : ℝ :=
  if p.2 then r (p.1,false) else -r (p.1,true)

private def pairedMatrix (r : Fin n → Slot n → ℝ) : Matrix (Slot n) (Slot n) ℝ :=
  Matrix.of fun (p q : Slot n) =>
    if p.2 then pairedRow (r p.1) q else r p.1 q

private def splitSlot (n : ℕ) : Slot n ≃ (Fin n ⊕ Fin n) where
  toFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  invFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  left_inv := by
    rintro ⟨i,b⟩
    cases b <;> rfl
  right_inv := by
    intro p
    cases p <;> rfl

private lemma blockDet (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks X Y (-Y) X).det =
      (X - Complex.I • Y).det * (X + Complex.I • Y).det := by
  let E : Matrix (Fin n) (Fin n) ℂ := 1
  let Z : Matrix (Fin n) (Fin n) ℂ := 0
  let T := Matrix.fromBlocks E Z (Complex.I • E) E
  let U := Matrix.fromBlocks (X - Complex.I • Y) Y Z (X + Complex.I • Y)
  have h : T * Matrix.fromBlocks X Y (-Y) X = U * T := by
    dsimp only [T,U,E,Z]
    simp only [Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add,sub_add_cancel,
      smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
    rw [add_comm (Complex.I • Y) X]
  have ht : T.det = 1 := by
    simp only [T,E,Z,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul,ht,one_mul,mul_one] at hd
  rw [hd]
  simp only [U,Z,Matrix.det_fromBlocks_zero₂₁]

private lemma pairedNonnegative (r : Fin n → Slot n → ℝ) :
    0 ≤ (pairedMatrix r).det := by
  let X : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => (r i (j,false) : ℂ)
  let Y : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => (r i (j,true) : ℂ)
  have hm : (pairedMatrix r).map Complex.ofRealHom =
      (Matrix.fromBlocks X Y (-Y) X).submatrix (splitSlot n) (splitSlot n) := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    cases a <;> cases b
    · rfl
    · rfl
    · exact Complex.ofReal_neg _
    · rfl
  have hc : (X + Complex.I • Y).map (starRingEnd ℂ) = X - Complex.I • Y := by
    apply Matrix.ext
    intro i j
    change starRingEnd ℂ ((r i (j,false) : ℂ) + Complex.I * (r i (j,true) : ℂ)) =
      (r i (j,false) : ℂ) - Complex.I * (r i (j,true) : ℂ)
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,sub_eq_add_neg]
  have hd : starRingEnd ℂ (X + Complex.I • Y).det = (X - Complex.I • Y).det :=
    ((starRingEnd ℂ).map_det _).trans (congrArg Matrix.det hc)
  have he : ((pairedMatrix r).det : ℂ) = ((pairedMatrix r).map Complex.ofRealHom).det :=
    Complex.ofRealHom.map_det _
  rw [hm,Matrix.det_submatrix_equiv_self,blockDet,← hd,mul_comm,Complex.mul_conj] at he
  have hr := congrArg Complex.re he
  change (pairedMatrix r).det = Complex.normSq (X + Complex.I • Y).det at hr
  rw [hr]
  exact Complex.normSq_nonneg _

private lemma rowDet (M : Matrix (Slot n) (Slot n) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Slot n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ p : Slot n, M p (σ p) := by
  first
  | exact Matrix.det_apply' M
  | exact (Matrix.det_transpose M).symm.trans (Matrix.det_apply' M.transpose)
  | rw [← Matrix.det_transpose M]
    simp only [Matrix.det_apply,Matrix.transpose_apply,Units.smul_def,zsmul_eq_mul]

private lemma expandProduct {ι : Type*} [Fintype ι] (a : Fin n → ι → ℝ) :
    (∏ i, ∑ k, a i k) = ∑ g : Fin n → ι, ∏ i, a i (g i) := by
  classical
  first
  | exact Fintype.prod_sum a
  | simp [Finset.prod_univ_sum]

private lemma positiveOfExpansion {ι : Type*} [Fintype ι]
    (A : Bilinear n) (w : ι → Slot n → ℝ)
    (ha : ∀ p q, A (axis p) (axis q) = ∑ k, w k p * pairedRow (w k) q)
    (f : Fin n → ι) (hf : 0 < (pairedMatrix (w ∘ f)).det) :
    0 < volumeCoefficient A := by
  classical
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold volumeCoefficient
  refine div_pos ?_ (mul_pos (pow_pos zero_lt_two _) hfac)
  have hd (g : Fin n → ι) :
      (pairedMatrix (w ∘ g)).det =
        ∑ σ : Equiv.Perm (Slot n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, w (g i) (σ (i,false)) * pairedRow (w (g i)) (σ (i,true)) := by
    rw [rowDet]
    refine Finset.sum_congr rfl ?_
    intro σ _
    refine congrArg (fun a : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * a) ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl ?_
    intro i _
    simp [Fintype.prod_bool,pairedMatrix,mul_comm]
  have hs : 0 < ∑ g : Fin n → ι, (pairedMatrix (w ∘ g)).det := by
    refine Finset.sum_pos' (fun g _ => pairedNonnegative (w ∘ g)) ?_
    exact ⟨f,Finset.mem_univ _,hf⟩
  simp_rw [hd] at hs
  rw [Finset.sum_comm] at hs
  simp_rw [ha,expandProduct,Finset.mul_sum]
  exact hs

/-- Orthogonal projection gives a Gram expansion on any finite family,
    including families with linear dependencies. -/
private lemma finiteGram {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : V → V → ℝ) (hs : ∀ x y, b x y = b y x)
    (hl : ∀ x y z : V, ∀ t : ℝ, b (x - t • y) z = b x z - t * b y z)
    (hz : ∀ x, b 0 x = 0) (hp : ∀ x, x ≠ 0 → 0 < b x x)
    (s : Finset ι) (v : ι → V) :
    ∃ m : ℕ, ∃ R : Fin m → ι → ℝ,
      ∀ i ∈ s, ∀ j ∈ s, b (v i) (v j) = ∑ k, R k i * R k j := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => exact ⟨0,fun _ _ => 0,by simp⟩
  | @insert i s _ ih =>
    let d := b (v i) (v i)
    let c (j : ι) := b (v j) (v i) / Real.sqrt d
    let w (j : ι) := v j - (b (v j) (v i) / d) • v i
    have wi : w i = 0 := by
      by_cases h : v i = 0
      · simp [w,h]
      · have hd : 0 < d := hp _ h
        change v i - (d / d) • v i = 0
        rw [div_self hd.ne',one_smul,sub_self]
    have hstep (j l : ι) :
        b (v j) (v l) = c j * c l + b (w j) (w l) := by
      by_cases h : v i = 0
      · have he (x : V) : b x (v i) = 0 := by rw [hs x _,h,hz]
        simp [c,w,he]
      have hd : 0 < d := hp _ h
      have hperp : b (v i) (w j) = 0 := by
        rw [hs (v i) (w j)]
        dsimp only [w]
        rw [hl]
        change b (v j) (v i) - b (v j) (v i) / d * d = 0
        rw [div_mul_cancel₀ _ hd.ne',sub_self]
      have hproj : b (w j) (w l) =
          b (v j) (v l) - b (v j) (v i) / d * b (v l) (v i) := by
        calc
          _ = b (v l) (w j) - b (v l) (v i) / d * b (v i) (w j) :=
            (hs (w j) (w l)).trans (hl (v l) (v i) (w j) (b (v l) (v i) / d))
          _ = b (w j) (v l) := by rw [hperp,mul_zero,sub_zero,hs (v l) (w j)]
          _ = _ := by
            dsimp only [w]
            rw [hl,hs (v i) (v l)]
      dsimp only [c]
      rw [div_mul_div_comm,← pow_two (Real.sqrt d),Real.sq_sqrt hd.le,hproj]
      ring
    obtain ⟨m,R,hR⟩ := ih w
    let Z (k : Fin m) (j : ι) := if j = i then (0 : ℝ) else R k j
    let U : Fin (m+1) → ι → ℝ := Fin.cons c Z
    refine ⟨m+1,U,?_⟩
    intro j hj l hl'
    rw [hstep j l,Fin.sum_univ_succ]
    simp only [U,Fin.cons_zero,Fin.cons_succ]
    refine congrArg (fun a : ℝ => c j * c l + a) ?_
    by_cases hj0 : j = i
    · subst j
      rw [wi,hz]
      simp [Z]
    by_cases hl0 : l = i
    · subst l
      rw [wi,hs _ 0,hz]
      simp [Z]
    have hj' := (Finset.mem_insert.mp hj).resolve_left hj0
    have hl'' := (Finset.mem_insert.mp hl').resolve_left hl0
    simpa only [Z,if_neg hj0,if_neg hl0] using hR j hj' l hl''

private def realPair (x y : Coord n) : ℝ :=
  ∑ i : Fin n, (x i).re * (y i).re

private lemma scaledRe (t : ℝ) (x : Coord n) (i : Fin n) :
    ((t • x) i).re = t * (x i).re :=
  map_smul Complex.reCLM t (x i)

/-- Reserve a positive multiple of the real coordinate squares.
    These rows provide a strictly positive term in the determinant sum. -/
private lemma smallRealPart (A : Bilinear n)
    (hp : ∀ x : Coord n, x ≠ 0 → 0 < A x (Complex.I • x)) :
    ∃ e : ℝ, 0 < e ∧ ∀ x : Coord n, x ≠ 0 →
      e * realPair x x < A x (Complex.I • x) := by
  have hn (x : Coord n) (hx : x ≠ 0) :
      ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Coord n) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases hex : (Metric.sphere (0 : Coord n) 1).Nonempty
  · let F (x : Coord n) := A x (Complex.I • x) / (realPair x x + 1)
    have hq (x : Coord n) : 0 < realPair x x + 1 := by
      unfold realPair
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
        zero_lt_one
    have hqc : Continuous (fun x : Coord n => realPair x x) := by
      unfold realPair
      fun_prop
    have hrot : Continuous (fun x : Coord n => Complex.I • x) :=
      (Complex.I • ContinuousLinearMap.id ℝ (Coord n)).continuous
    have hfc : Continuous F :=
      (A.continuous.clm_apply hrot).div (hqc.add continuous_const) (fun x => (hq x).ne')
    obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0 : Coord n) 1).exists_isMinOn hex hfc.continuousOn
    have hv0 : v ≠ 0 := by
      intro h
      rw [h,Metric.mem_sphere,dist_self] at hv
      exact zero_ne_one hv
    have he : 0 < F v := div_pos (hp _ hv0) (hq v)
    refine ⟨F v,he,?_⟩
    intro x hx
    let t := ‖x‖⁻¹
    have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hx)
    have hle : F v ≤ F (t • x) := hmin (hn x hx)
    have hb : F v * (realPair (t • x) (t • x) + 1) ≤
        A (t • x) (Complex.I • (t • x)) := (le_div_iff₀ (hq _)).mp hle
    have hlt : F v * realPair (t • x) (t • x) < A (t • x) (Complex.I • (t • x)) :=
      (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) he).trans_le hb
    have hqscale : realPair (t • x) (t • x) = t * t * realPair x x := by
      unfold realPair
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [scaledRe,mul_mul_mul_comm]
    have hascale : A (t • x) (Complex.I • (t • x)) = t * t * A x (Complex.I • x) := by
      rw [smul_comm Complex.I t x]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_assoc]
    rw [hqscale,hascale,mul_left_comm (F v) (t * t)] at hlt
    by_contra h
    exact (not_le_of_gt hlt) (mul_le_mul_of_nonneg_left (le_of_not_gt h) (mul_pos ht ht).le)
  · exact ⟨1,zero_lt_one,fun x hx => (hex ⟨_,hn x hx⟩).elim⟩

private lemma rotateAxis (i : Fin n) :
    Complex.I • axis (i,false) = axis (i,true) := by
  funext j
  by_cases h : j = i <;> simp [axis,h]

/-- Strict positivity of the alternating exterior-power coefficient in
    the real coordinates of the normalized Mabuchi potential model. -/
theorem positiveVolumeCoefficient (A : Bilinear n)
    (ha : ∀ x, A x x = 0)
    (hJ : ∀ x y : Coord n, A (Complex.I • x) (Complex.I • y) = A x y)
    (hp : ∀ x : Coord n, x ≠ 0 → 0 < A x (Complex.I • x)) :
    0 < volumeCoefficient A := by
  classical
  obtain ⟨e,he,hsmall⟩ := smallRealPart A hp
  let B (x y : Coord n) := A x (Complex.I • y) - e * realPair x y
  have skew (x y : Coord n) : A x y = -A y x := by
    have h := ha (x+y)
    rw [map_add A x y,ContinuousLinearMap.add_apply,map_add (A x) x y,
      map_add (A y) x y,ha x,ha y,zero_add,add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hs (x y : Coord n) : B x y = B y x := by
    have h1 : A x (Complex.I • y) = A y (Complex.I • x) := by
      rw [← hJ x (Complex.I • y),smul_smul,Complex.I_mul_I,neg_one_smul,
        map_neg,skew (Complex.I • x) y,neg_neg]
    have h2 : realPair x y = realPair y x := by
      unfold realPair
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    dsimp only [B]
    rw [h1,h2]
  have hl (x y z : Coord n) (t : ℝ) : B (x - t • y) z = B x z - t * B y z := by
    have hq : realPair (x - t • y) z = realPair x z - t * realPair y z := by
      unfold realPair
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Pi.sub_apply,Complex.sub_re,scaledRe,sub_mul,mul_assoc]
    dsimp only [B]
    rw [map_sub,ContinuousLinearMap.sub_apply,map_smul A t y,
      ContinuousLinearMap.smul_apply,smul_eq_mul,hq]
    ring
  have hz (x : Coord n) : B 0 x = 0 := by simp [B,realPair]
  have hpos (x : Coord n) (hx : x ≠ 0) : 0 < B x x := sub_pos.mpr (hsmall x hx)
  obtain ⟨m,R,hR⟩ := finiteGram B hs hl hz hpos
    (Finset.univ : Finset (Slot n)) (fun p => axis p)
  let W : (Fin n ⊕ Fin m) → Slot n → ℝ :=
    Sum.elim (fun i p => Real.sqrt e * (axis p i).re) R
  have hrep (p q : Slot n) : A (axis p) (Complex.I • axis q) =
      ∑ k, W k p * W k q := by
    rw [Fintype.sum_sum_type]
    change _ = (∑ i : Fin n, (Real.sqrt e * (axis p i).re) *
      (Real.sqrt e * (axis q i).re)) + ∑ i : Fin m, R i p * R i q
    rw [← hR p (Finset.mem_univ _) q (Finset.mem_univ _)]
    have hh : (∑ i : Fin n, (Real.sqrt e * (axis p i).re) *
        (Real.sqrt e * (axis q i).re)) = e * realPair (axis p) (axis q) := by
      unfold realPair
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [mul_mul_mul_comm,← pow_two (Real.sqrt e),Real.sq_sqrt he.le]
    rw [hh]
    dsimp only [B]
    ring
  have hexp (p q : Slot n) : A (axis p) (axis q) =
      ∑ k, W k p * pairedRow (W k) q := by
    rcases q with ⟨i,b⟩
    cases b
    · change _ = ∑ k, W k p * (-W k (i,true))
      simp only [mul_neg,Finset.sum_neg_distrib]
      rw [← hrep p (i,true),← rotateAxis i,smul_smul,Complex.I_mul_I,
        neg_one_smul,map_neg,neg_neg]
    · change _ = ∑ k, W k p * W k (i,false)
      rw [← hrep p (i,false),rotateAxis i]
  refine positiveOfExpansion A W hexp (fun i => Sum.inl i) ?_
  have hm : pairedMatrix (W ∘ (fun i => Sum.inl i)) =
      Real.sqrt e • (1 : Matrix (Slot n) (Slot n) ℝ) := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    cases a <;> cases b <;> by_cases hij : i = j <;>
      simp [pairedMatrix,pairedRow,W,axis,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,hij]
  rw [hm,Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_pos (Real.sqrt_pos.mpr he) _

end ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation
end
