import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NzLean.Algebra.SemisimpleCompactRealForm

noncomputable section

open LieAlgebra
open scoped Matrix

/-
Associated bundles, Definition 2.34, line 1051. This is the auxiliary
Lie algebra assertion for the semisimple factor in `ReductiveComplexGroup`.

We implement the compact conjugation argument in matrix coordinates.
On the ambient matrix units the conjugation sends Eᵢⱼ to -Eⱼᵢ and on
real diagonal matrices it is negation. We obtain a realization stable
under this conjugation by minimizing the sum of squared matrix norms in
the closure of the change-of-basis orbit of the adjoint representation.
This constructs the compatible conjugation without assuming the existence
of a normalized Chevalley basis. Orthogonal expansions and the trace
formula give the fixed real form and the sign of its Killing form.
-/

private abbrev Mat (ι : Type*) := Matrix ι ι ℂ

private abbrev Entries (ι : Type*) := ι → ι → ι → ℂ

private lemma sumContinuous {X B α : Type*} [TopologicalSpace X]
    [AddCommMonoid B] [TopologicalSpace B] [ContinuousAdd B]
    {s : Finset α} {f : X → α → B}
    (hf : ∀ i, Continuous (fun x => f x i)) :
    Continuous (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma sumRe {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Complex.add_re, ih]

private lemma doubleBound {α β : Type*} {s : Finset α} {t : Finset β}
    (f : α → β → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    {i : α} {j : β} (hi : i ∈ s) (hj : j ∈ t) :
    f i j ≤ ∑ a ∈ s, ∑ b ∈ t, f a b := by
  exact (Finset.single_le_sum (f := f i) (fun b _ => hf i b) hj).trans
    (Finset.single_le_sum (f := fun a => ∑ b ∈ t, f a b)
      (fun a _ => Finset.sum_nonneg (fun b _ => hf a b)) hi)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def br (A B : Mat ι) : Mat ι := A * B - B * A

private lemma brStar (A B : Mat ι) : (br A B)ᴴ = br Bᴴ Aᴴ := by
  simp only [br, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]

private lemma brAddL (A B C : Mat ι) :
    br (A + B) C = br A C + br B C := by
  simp only [br, add_mul, mul_add]
  abel

private lemma brAddR (A B C : Mat ι) :
    br A (B + C) = br A B + br A C := by
  simp only [br, add_mul, mul_add]
  abel

private lemma brSmulL (r : ℂ) (A B : Mat ι) :
    br (r • A) B = r • br A B := by
  simp only [br, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma brSmulR (r : ℂ) (A B : Mat ι) :
    br A (r • B) = r • br A B := by
  simp only [br, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma brJacobi (A B C : Mat ι) :
    br (br A B) C = br A (br B C) - br B (br A C) := by
  simp only [br, mul_sub, sub_mul, mul_assoc]
  abel

private lemma traceSum {α : Type*} (s : Finset α) (f : α → Mat ι) :
    Matrix.trace (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.trace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Matrix.trace_add, ih]

/- The Hermitian form is linear in its first argument. -/
private def ip (A B : Mat ι) : ℂ := Matrix.trace (A * Bᴴ)

private def Q (A : Mat ι) : ℝ := (ip A A).re

private lemma ipSym (A B : Mat ι) : ip A B = star (ip B A) := by
  unfold ip
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

private lemma ipAddL (A B C : Mat ι) :
    ip (A + B) C = ip A C + ip B C := by
  simp only [ip, add_mul, Matrix.trace_add]

private lemma ipAddR (A B C : Mat ι) :
    ip A (B + C) = ip A B + ip A C := by
  simp only [ip, Matrix.conjTranspose_add, mul_add, Matrix.trace_add]

private lemma ipSubL (A B C : Mat ι) :
    ip (A - B) C = ip A C - ip B C := by
  simp only [ip, sub_mul, Matrix.trace_sub]

private lemma ipSubR (A B C : Mat ι) :
    ip A (B - C) = ip A B - ip A C := by
  simp only [ip, Matrix.conjTranspose_sub, mul_sub, Matrix.trace_sub]

private lemma ipSmulL (r : ℂ) (A B : Mat ι) :
    ip (r • A) B = r * ip A B := by
  simp only [ip, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

private lemma ipSmulR (r : ℂ) (A B : Mat ι) :
    ip A (r • B) = star r * ip A B := by
  simp only [ip, Matrix.conjTranspose_smul, mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]

private lemma ipSum {α : Type*} (s : Finset α) (f : α → Mat ι) (B : Mat ι) :
    ip (∑ i ∈ s, f i) B = ∑ i ∈ s, ip (f i) B := by
  simp only [ip, Finset.sum_mul, traceSum]

private lemma ipBr (A B C : Mat ι) :
    ip (br A B) C = ip B (br Aᴴ C) := by
  unfold ip
  rw [brStar, Matrix.conjTranspose_conjTranspose]
  simp only [br, sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [← mul_assoc B Cᴴ A, Matrix.trace_mul_comm (B * Cᴴ) A]

private lemma qFormula (A : Mat ι) :
    Q A = ∑ i, ∑ j, Complex.normSq (A i j) := by
  change (∑ i, (A * Aᴴ) i i).re = _
  simp only [sumRe, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma qCast (A : Mat ι) : (Q A : ℂ) = ip A A := by
  have h := congrArg Complex.im (ipSym A A)
  simp only [Complex.star_def, Complex.conj_im] at h
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith

private lemma qNonneg (A : Mat ι) : 0 ≤ Q A := by
  rw [qFormula]
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

private lemma entryBound (A : Mat ι) (i j : ι) : ‖A i j‖ ^ 2 ≤ Q A := by
  rw [← Complex.normSq_eq_norm_sq, qFormula]
  exact doubleBound (fun a b => Complex.normSq (A a b))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i) (Finset.mem_univ j)

private lemma zeroOfQ {A : Mat ι} (h : Q A = 0) : A = 0 := by
  apply Matrix.ext
  intro i j
  have he := entryBound A i j
  rw [h] at he
  change A i j = 0
  by_contra hn
  exact (pow_pos (norm_pos_iff.mpr hn) 2).not_ge he

private lemma qPos {A : Mat ι} (h : A ≠ 0) : 0 < Q A :=
  lt_of_le_of_ne (qNonneg A) (fun e => h (zeroOfQ e.symm))

private lemma qZero : Q (0 : Mat ι) = 0 := by simp [Q, ip]

/- Finite orthogonal expansions and the equality case of Bessel's inequality. -/
private def ON (s : Finset (Mat ι)) : Prop :=
  (∀ X ∈ s, ip X X = 1) ∧
    ∀ X ∈ s, ∀ Y ∈ s, X ≠ Y → ip X Y = 0

private abbrev spanM (s : Finset (Mat ι)) := Submodule.span ℂ (s : Set (Mat ι))

private lemma spanMember {s : Finset (Mat ι)} {X : Mat ι} (hx : X ∈ s) :
    X ∈ spanM s :=
  Submodule.subset_span (show X ∈ (s : Set (Mat ι)) from hx)

private def proj (s : Finset (Mat ι)) (X : Mat ι) : Mat ι :=
  ∑ Y ∈ s, ip X Y • Y

private lemma projMem (s : Finset (Mat ι)) (X : Mat ι) : proj s X ∈ spanM s := by
  unfold proj
  apply Submodule.sum_mem
  intro Y hY
  exact (spanM s).smul_mem _ (spanMember hY)

private lemma residual {s : Finset (Mat ι)} (hs : ON s) (X : Mat ι)
    {Z : Mat ι} (hZ : Z ∈ spanM s) : ip (X - proj s X) Z = 0 := by
  classical
  refine Submodule.span_induction
    (p := fun Y _ => ip (X - proj s X) Y = 0) ?_ ?_ ?_ ?_ hZ
  · intro Y hY
    have hY' : Y ∈ s := hY
    change ip (X - proj s X) Y = 0
    simp only [ipSubL, proj, ipSum, ipSmulL]
    rw [Finset.sum_eq_single_of_mem Y hY']
    · simp only [hs.1 Y hY', mul_one, sub_self]
    · intro Z hZ hne
      simp only [hs.2 Z hZ Y hY' hne, mul_zero]
  · simp [ip]
  · intro A B _ _ ha hb
    change ip (X - proj s X) (A + B) = 0
    rw [ipAddR, ha, hb, add_zero]
  · intro r A _ ha
    change ip (X - proj s X) (r • A) = 0
    rw [ipSmulR, ha, mul_zero]

private lemma projEq {s : Finset (Mat ι)} (hs : ON s) {X : Mat ι}
    (hx : X ∈ spanM s) : proj s X = X := by
  symm
  apply sub_eq_zero.mp
  apply zeroOfQ
  rw [Q, residual hs X ((spanM s).sub_mem hx (projMem s X)), Complex.zero_re]

private lemma projGap {s : Finset (Mat ι)} (hs : ON s) (X : Mat ι) :
    Q (X - proj s X) = Q X - ∑ Y ∈ s, Complex.normSq (ip X Y) := by
  have hp := residual hs X (projMem s X)
  have he : (ip (proj s X) X).re = ∑ Y ∈ s, Complex.normSq (ip X Y) := by
    simp only [proj, ipSum, ipSmulL, sumRe]
    refine Finset.sum_congr rfl ?_
    intro Y _
    rw [ipSym Y X, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  unfold Q
  rw [ipSubR, hp, sub_zero, ipSubL, Complex.sub_re, he]

private lemma enlargeON {s : Finset (Mat ι)} {W : Submodule ℂ (Mat ι)}
    (hs : ON s) (hlt : spanM s < W) :
    ∃ t : Finset (Mat ι), ON t ∧ spanM s < spanM t ∧ spanM t ≤ W := by
  classical
  obtain ⟨X, hx, hxn⟩ : ∃ X ∈ W, X ∉ spanM s := by
    by_contra h
    apply hlt.not_ge
    intro X hx
    by_contra hn
    exact h ⟨X, hx, hn⟩
  let Y := X - proj s X
  have hy : Y ∉ spanM s := by
    intro he
    exact hxn (by simpa [Y] using (spanM s).add_mem he (projMem s X))
  have hy0 : Y ≠ 0 := by
    intro he
    apply hy
    rw [he]
    exact (spanM s).zero_mem
  let r := Real.sqrt (Q Y)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (qPos hy0)).ne'
  have hc : (r : ℂ) ≠ 0 := by
    intro h
    exact hr (by simpa using congrArg Complex.re h)
  have hr2 : (r : ℂ) * r = ip Y Y := by
    rw [← Complex.ofReal_mul, ← pow_two]
    change ((Real.sqrt (Q Y) ^ 2 : ℝ) : ℂ) = _
    rw [Real.sq_sqrt (qNonneg Y), qCast]
  let Z := (r : ℂ)⁻¹ • Y
  have hz : (r : ℂ) • Z = Y := by
    change (r : ℂ) • (r : ℂ)⁻¹ • Y = Y
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hzn : ip Z Z = 1 := by
    have hstar : star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by simp
    change ip ((r : ℂ)⁻¹ • Y) ((r : ℂ)⁻¹ • Y) = 1
    rw [ipSmulL, ipSmulR, hstar, ← hr2,
      ← mul_assoc (r : ℂ)⁻¹ (r : ℂ) (r : ℂ), inv_mul_cancel₀ hc,
      one_mul, inv_mul_cancel₀ hc]
  have hzo (A : Mat ι) (ha : A ∈ s) : ip Z A = 0 := by
    change ip ((r : ℂ)⁻¹ • (X - proj s X)) A = 0
    rw [ipSmulL, residual hs X (spanMember ha), mul_zero]
  have hnew : ON (insert Z s) := by
    constructor
    · intro A ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hzn
      · exact hs.1 A ha
    · intro A ha B hb hn
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (hn rfl).elim
        · exact hzo B hb
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · rw [ipSym, hzo A ha, star_zero]
        · exact hs.2 A ha B hb hn
  have hle : spanM s ≤ spanM (insert Z s) := by
    apply Submodule.span_le.mpr
    intro A ha
    have ha' : A ∈ s := ha
    exact spanMember (show A ∈ insert Z s from Finset.mem_insert.mpr (Or.inr ha'))
  refine ⟨insert Z s, hnew, lt_of_le_not_ge hle ?_, ?_⟩
  · intro hrev
    have hz' : Z ∈ spanM s := hrev (spanMember (Finset.mem_insert_self Z s))
    apply hy
    rw [← hz]
    exact (spanM s).smul_mem _ hz'
  · apply Submodule.span_le.mpr
    intro A ha
    have ha' : A ∈ insert Z s := ha
    rcases Finset.mem_insert.mp ha' with rfl | ha'
    · exact W.smul_mem (r : ℂ)⁻¹ (W.sub_mem hx (hlt.le (projMem s X)))
    · exact hlt.le (spanMember ha')

private lemma existsON (W : Submodule ℂ (Mat ι)) :
    ∃ s : Finset (Mat ι), ON s ∧ spanM s = W := by
  classical
  letI : FiniteDimensional ℂ (Mat ι) := by infer_instance
  have aux (n : ℕ) : ∀ s : Finset (Mat ι), ON s → spanM s ≤ W →
      Module.finrank ℂ W ≤ Module.finrank ℂ (spanM s) + n →
      ∃ t : Finset (Mat ι), ON t ∧ spanM t = W := by
    induction n with
    | zero =>
      intro s hs hle hd
      by_cases he : spanM s = W
      · exact ⟨s, hs, he⟩
      · have h := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle he)
        omega
    | succ n ih =>
      intro s hs hle hd
      by_cases he : spanM s = W
      · exact ⟨s, hs, he⟩
      · obtain ⟨t, ht, hst, htw⟩ := enlargeON hs (lt_of_le_of_ne hle he)
        have h := Submodule.finrank_lt_finrank_of_lt hst
        exact ih t ht htw (by omega)
  exact aux (Module.finrank ℂ W) ∅ (by simp [ON]) (by simp [spanM]) (by omega)

/- The optimization takes place in the finite product of matrix entries. -/
private def MC {X : Type*} [TopologicalSpace X] (F : X → Mat ι) : Prop :=
  ∀ i j, Continuous (fun x => F x i j)

private lemma mcConst {X : Type*} [TopologicalSpace X] (A : Mat ι) :
    MC (fun _ : X => A) := fun _ _ => continuous_const

private lemma mcMul {X : Type*} [TopologicalSpace X] {F G : X → Mat ι}
    (hf : MC F) (hg : MC G) : MC (fun x => F x * G x) := by
  intro i j
  simp only [Matrix.mul_apply]
  apply sumContinuous
  intro k
  exact (hf i k).mul (hg k j)

private lemma mcBr {X : Type*} [TopologicalSpace X] {F G : X → Mat ι}
    (hf : MC F) (hg : MC G) : MC (fun x => br (F x) (G x)) := by
  intro i j
  exact (mcMul hf hg i j).sub (mcMul hg hf i j)

private lemma mcTrace {X : Type*} [TopologicalSpace X] {F : X → Mat ι}
    (hf : MC F) : Continuous (fun x => Matrix.trace (F x)) := by
  change Continuous (fun x => ∑ i, F x i i)
  apply sumContinuous
  intro i
  exact hf i i

private lemma mcIP {X : Type*} [TopologicalSpace X] {F G : X → Mat ι}
    (hf : MC F) (hg : MC G) : Continuous (fun x => ip (F x) (G x)) := by
  have ht : MC (fun x => (G x)ᴴ) := by
    intro i j
    simp only [Matrix.conjTranspose_apply]
    exact (hg j i).star
  exact mcTrace (mcMul hf ht)

private def family (v : Entries ι) (i : ι) : Mat ι := Matrix.of (v i)

private lemma mcFamily (i : ι) : MC (fun v : Entries ι => family v i) := by
  intro j k
  have hi : Continuous (fun v : Entries ι => v i) := continuous_apply i
  have hj : Continuous (fun u : ι → ι → ℂ => u j) := continuous_apply j
  have hk : Continuous (fun t : ι → ℂ => t k) := continuous_apply k
  exact hk.comp (hj.comp hi)

private def energy (A : ι → Mat ι) : ℝ := ∑ i, Q (A i)

private lemma energyContinuous : Continuous (fun v : Entries ι => energy (family v)) := by
  unfold energy
  apply sumContinuous
  intro i
  exact Complex.continuous_re.comp (mcIP (mcFamily i) (mcFamily i))

private def changeBasis (g h : Mat ι) (v : Entries ι) : Entries ι :=
  fun i j k => (g * family v i * h) j k

private lemma changeContinuous (g h : Mat ι) : Continuous (changeBasis g h) := by
  refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
  exact mcMul (mcMul (mcConst g) (mcFamily i)) (mcConst h) j k

private def orbit (v : Entries ι) : Set (Entries ι) :=
  {w | ∃ g h : Mat ι, h * g = 1 ∧ w = changeBasis g h v}

private lemma orbitSelf (v : Entries ι) : v ∈ orbit v := by
  refine ⟨1, 1, one_mul _, ?_⟩
  funext i j k
  have he : family v i = 1 * family v i * 1 := by rw [one_mul, mul_one]
  exact congrArg (fun A : Mat ι => A j k) he

private lemma changeClosure {v w : Entries ι} (hw : w ∈ closure (orbit v))
    (g h : Mat ι) (hg : h * g = 1) :
    changeBasis g h w ∈ closure (orbit v) := by
  have hs : orbit v ⊆ (changeBasis g h) ⁻¹' closure (orbit v) := by
    rintro _ ⟨a, b, hab, rfl⟩
    change changeBasis g h (changeBasis a b v) ∈ closure (orbit v)
    apply subset_closure
    refine ⟨g * a, b * h, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc h g a, hg, one_mul, hab]
    · funext i j k
      have he : g * (a * family v i * b) * h =
          g * a * family v i * (b * h) := by simp only [mul_assoc]
      exact congrArg (fun A : Mat ι => A j k) he
  exact closure_minimal hs (isClosed_closure.preimage (changeContinuous g h)) hw

private def Minimal (A : ι → Mat ι) : Prop :=
  ∀ g h : Mat ι, h * g = 1 → energy A ≤ energy (fun i => g * A i * h)

private lemma existsMinimal (v : Entries ι) :
    ∃ w ∈ closure (orbit v), Minimal (family w) := by
  let E := fun u : Entries ι => energy (family u)
  let D : Set ℂ := Metric.closedBall 0 (E v + 1)
  let K : Set (Entries ι) := Set.pi Set.univ fun _ =>
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => D
  have hd : IsCompact D := isCompact_closedBall _ _
  have hk : IsCompact K := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hd
  have hb (u : Entries ι) (hu : E u ≤ E v) : u ∈ K := by
    intro i _ j _ k _
    change u i j k ∈ Metric.closedBall (0 : ℂ) (E v + 1)
    rw [Metric.mem_closedBall, dist_zero_right]
    have he : ‖u i j k‖ ^ 2 ≤ E v :=
      (entryBound (family u i) j k).trans
        ((Finset.single_le_sum (f := fun t => Q (family u t))
          (fun t _ => qNonneg _) (Finset.mem_univ i)).trans hu)
    nlinarith [sq_nonneg ‖u i j k‖, sq_nonneg (‖u i j k‖ - 1)]
  have hv : v ∈ closure (orbit v) := subset_closure (orbitSelf v)
  have hc : IsCompact (K ∩ closure (orbit v)) := hk.inter_right isClosed_closure
  have he : Continuous E := energyContinuous
  obtain ⟨w, hw, hm⟩ := hc.exists_isMinOn ⟨v, hb v le_rfl, hv⟩ he.continuousOn
  have small (u : Entries ι) (hu : E u ≤ E v) (hu' : u ∈ closure (orbit v)) :
      E w ≤ E u := by
    have hmem : u ∈ K ∩ closure (orbit v) := ⟨hb u hu, hu'⟩
    exact hm hmem
  refine ⟨w, hw.2, ?_⟩
  intro g h hg
  change E w ≤ E (changeBasis g h w)
  by_cases hbound : E (changeBasis g h w) ≤ E v
  · exact small _ hbound (changeClosure hw.2 g h hg)
  · exact (small v le_rfl hv).trans (lt_of_not_ge hbound).le

/- For X² = 0 the inverse of 1 + tX is 1 - tX. -/
private def moment (A : ι → Mat ι) : Mat ι := ∑ i, br (A i) (A i)ᴴ

private def variation (X A : Mat ι) (t : ℝ) : Mat ι :=
  br X A - (t : ℂ) • (X * A * X)

private def slope (X A : Mat ι) (t : ℝ) : ℝ :=
  2 * (ip (variation X A t) A).re + t * Q (variation X A t)

private lemma variationIdentity (X A : Mat ι) (t : ℝ) :
    (1 + (t : ℂ) • X) * A * (1 - (t : ℂ) • X) =
      A + (t : ℂ) • variation X A t := by
  simp only [variation, br, mul_sub, add_mul, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  abel

private lemma qChange (A B : Mat ι) (t : ℝ) :
    Q (A + (t : ℂ) • B) - Q A =
      t * (2 * (ip B A).re + t * Q B) := by
  have ht : star (t : ℂ) = (t : ℂ) := by simp
  have hab : (ip A B).re = (ip B A).re := by
    rw [ipSym A B, Complex.star_def, Complex.conj_re]
  simp only [Q, ipAddL, ipAddR, ipSmulL, ipSmulR, ht, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hab]
  ring

private lemma slopeContinuous (X A : Mat ι) : Continuous (slope X A) := by
  have hd : MC (variation X A) := by
    intro i j
    change Continuous (fun t : ℝ => br X A i j - (t : ℂ) * (X * A * X) i j)
    exact continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  unfold slope Q
  exact (continuous_const.mul (Complex.continuous_re.comp (mcIP hd (mcConst A)))).add
    (continuous_id.mul (Complex.continuous_re.comp (mcIP hd hd)))

private lemma slopeZero (X A : Mat ι) :
    slope X A 0 = 2 * (Matrix.trace (X * br A Aᴴ)).re := by
  have he : ip (br X A) A = Matrix.trace (X * br A Aᴴ) := by
    simp only [ip, br, sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [← mul_assoc X Aᴴ A, Matrix.trace_mul_comm (X * Aᴴ) A]
  simp [slope, variation, he]

open Set in
private lemma vanishedSlope {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ t : ℝ, 0 ≤ t * f t) : f 0 = 0 := by
  apply le_antisymm
  · have hs : Set.Iio (0 : ℝ) ⊆ {t | f t ≤ 0} := by
      intro t ht
      change f t ≤ 0
      by_contra h
      exact (mul_neg_of_neg_of_pos (show t < 0 from ht) (lt_of_not_ge h)).not_ge (hn t)
    have h := closure_minimal hs (isClosed_le hc continuous_const)
    rw [closure_Iio] at h
    have hz : (0 : ℝ) ∈ Set.Iic 0 := by simp
    exact h hz
  · have hs : Set.Ioi (0 : ℝ) ⊆ {t | 0 ≤ f t} := by
      intro t ht
      change 0 ≤ f t
      by_contra h
      exact (mul_neg_of_pos_of_neg (show 0 < t from ht) (lt_of_not_ge h)).not_ge (hn t)
    have h := closure_minimal hs (isClosed_le continuous_const hc)
    rw [closure_Ioi] at h
    have hz : (0 : ℝ) ∈ Set.Ici 0 := by simp
    exact h hz

private lemma minimalVariation {A : ι → Mat ι} (hm : Minimal A)
    (X : Mat ι) (hx : X * X = 0) : (Matrix.trace (X * moment A)).re = 0 := by
  let f := fun t : ℝ => ∑ i, slope X (A i) t
  have hc : Continuous f := by
    unfold f
    apply sumContinuous
    intro i
    exact slopeContinuous X (A i)
  have hn (t : ℝ) : 0 ≤ t * f t := by
    have hinv : (1 - (t : ℂ) • X) * (1 + (t : ℂ) • X) = 1 := by
      rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
        hx, smul_zero, smul_zero, add_zero, add_sub_cancel_right]
    have h := sub_nonneg.mpr (hm _ _ hinv)
    unfold energy at h
    rw [← Finset.sum_sub_distrib] at h
    change 0 ≤ t * ∑ i, slope X (A i) t
    rw [Finset.mul_sum]
    simpa only [variationIdentity, qChange, slope] using h
  have h0 := vanishedSlope hc hn
  have hform : f 0 = 2 * (Matrix.trace (X * moment A)).re := by
    simp only [f, slopeZero, moment, Finset.mul_sum, traceSum, sumRe]
  rw [hform] at h0
  exact (mul_eq_zero.mp h0).resolve_left two_ne_zero

private def unitEntry (i j : ι) : Mat ι :=
  Matrix.of fun a b => if a = i then if b = j then 1 else 0 else 0

private lemma unitEntryMul (i j : ι) (A : Mat ι) (a b : ι) :
    (unitEntry i j * A) a b = if a = i then A j b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · by_cases h : a = i <;> simp [unitEntry, h]
  · intro k _ hk
    simp [unitEntry, hk]

private lemma unitEntryProd (i j k l : ι) :
    unitEntry i j * unitEntry k l = if j = k then unitEntry i l else 0 := by
  apply Matrix.ext
  intro a b
  rw [unitEntryMul]
  by_cases h : j = k <;> simp [unitEntry, h]

private lemma traceUnitEntry (i j : ι) (A : Mat ι) :
    Matrix.trace (unitEntry i j * A) = A j i := by
  change (∑ k, (unitEntry i j * A) k k) = A j i
  simp [unitEntryMul]

private lemma centralTest (D : Mat ι)
    (h : ∀ X : Mat ι, X * X = 0 → Matrix.trace (X * D) = 0) :
    ∀ B : Mat ι, br D B = 0 := by
  have hoff (i j : ι) (hne : i ≠ j) : D i j = 0 := by
    have ht := h (unitEntry j i) (by simp [unitEntryProd, hne])
    rwa [traceUnitEntry] at ht
  have hdiag (i j : ι) : D i i = D j j := by
    by_cases he : i = j
    · rw [he]
    have hji : j ≠ i := fun e => he (Eq.symm e)
    let X := unitEntry i i + unitEntry i j - unitEntry j i - unitEntry j j
    have hx : X * X = 0 := by
      simp [X, sub_mul, add_mul, mul_sub, mul_add, unitEntryProd, he, hji] <;> abel
    have ht := h X hx
    simpa [X, sub_mul, add_mul, Matrix.trace_sub, Matrix.trace_add,
      traceUnitEntry, hoff i j he, hoff j i hji, sub_eq_zero] using ht
  intro B
  unfold br
  apply sub_eq_zero.mpr
  apply Matrix.ext
  intro i j
  calc
    (D * B) i j = D i i * B i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      intro k _ hk
      rw [hoff i k hk.symm, zero_mul]
    _ = B i j * D j j := by rw [hdiag i j, mul_comm]
    _ = (B * D) i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      intro k _ hk
      rw [hoff k j hk, mul_zero]

private lemma centralMoment {A : ι → Mat ι} (hm : Minimal A) :
    ∀ B : Mat ι, br (moment A) B = 0 := by
  refine centralTest (moment A) ?_
  intro X hx
  have hre := minimalVariation hm X hx
  have him := minimalVariation hm (Complex.I • X) (by
    rw [smul_mul_assoc, mul_smul_comm, hx, smul_zero, smul_zero])
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul] at him
  apply Complex.ext
  · exact hre
  · simpa [Complex.mul_re] using him

/- Equality of the sums of squared commutator norms forces an invariant
subspace to be invariant under the adjoint commutators as well. -/
private lemma commutatorBalance {A : ι → Mat ι} (hm : Minimal A) (Y : Mat ι) :
    (∑ i, Q (br (A i)ᴴ Y)) = ∑ i, Q (br (A i) Y) := by
  have h : (∑ i, br (br (A i) (A i)ᴴ) Y) = 0 := by
    have hx := centralMoment hm Y
    change (∑ i, br (A i) (A i)ᴴ) * Y - Y * (∑ i, br (A i) (A i)ᴴ) = 0 at hx
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib] at hx
    exact hx
  have he := congrArg (fun Z => ip Z Y) h
  change ip (∑ i, br (br (A i) (A i)ᴴ) Y) Y = ip 0 Y at he
  have hi (X : Mat ι) : ip (br (br X Xᴴ) Y) Y =
      ip (br Xᴴ Y) (br Xᴴ Y) - ip (br X Y) (br X Y) := by
    rw [brJacobi, ipSubL, ipBr X (br Xᴴ Y) Y,
      ipBr Xᴴ (br X Y) Y, Matrix.conjTranspose_conjTranspose]
  have hz : ip (0 : Mat ι) Y = 0 := by simp [ip]
  rw [ipSum, hz] at he
  simp only [hi, Finset.sum_sub_distrib, sub_eq_zero] at he
  simpa only [sumRe, Q] using congrArg Complex.re he

private lemma adjointInvariant {A : ι → Mat ι} (hm : Minimal A)
    (W : Submodule ℂ (Mat ι)) (ha : ∀ i, A i ∈ W)
    (hw : ∀ X ∈ W, ∀ Y ∈ W, br X Y ∈ W) :
    ∀ i Y, Y ∈ W → br (A i)ᴴ Y ∈ W := by
  classical
  obtain ⟨s, hs, he⟩ := existsON W
  have hmem (X : Mat ι) (hx : X ∈ s) : X ∈ W := by
    rw [← he]
    exact spanMember hx
  have gap (i : ι) :
      (∑ X ∈ s, Q (br (A i)ᴴ X - proj s (br (A i)ᴴ X))) =
        (∑ X ∈ s, Q (br (A i)ᴴ X)) - ∑ X ∈ s, Q (br (A i) X) := by
    simp only [projGap hs]
    rw [Finset.sum_sub_distrib]
    apply congrArg (fun r : ℝ => (∑ X ∈ s, Q (br (A i)ᴴ X)) - r)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro Y hy
    have hys : br (A i) Y ∈ spanM s := by
      rw [he]
      exact hw _ (ha i) _ (hmem Y hy)
    have hp := projGap hs (br (A i) Y)
    rw [projEq hs hys, sub_self, qZero] at hp
    rw [sub_eq_zero.mp hp.symm]
    refine Finset.sum_congr rfl ?_
    intro X _
    rw [ipBr, Matrix.conjTranspose_conjTranspose, ipSym X (br (A i) Y)]
    simp
  have hall : (∑ i, ∑ X ∈ s, Q (br (A i)ᴴ X - proj s (br (A i)ᴴ X))) = 0 := by
    simp only [gap]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    calc
      _ = ∑ X ∈ s, ∑ i, Q (br (A i)ᴴ X) := Finset.sum_comm
      _ = ∑ X ∈ s, ∑ i, Q (br (A i) X) :=
        Finset.sum_congr rfl fun X _ => commutatorBalance hm X
      _ = _ := Finset.sum_comm
  have hbase (i : ι) (X : Mat ι) (hx : X ∈ s) : br (A i)ᴴ X ∈ W := by
    have h : Q (br (A i)ᴴ X - proj s (br (A i)ᴴ X)) ≤
        ∑ k, ∑ Z ∈ s, Q (br (A k)ᴴ Z - proj s (br (A k)ᴴ Z)) :=
      doubleBound (fun k Z => Q (br (A k)ᴴ Z - proj s (br (A k)ᴴ Z)))
        (fun _ _ => qNonneg _) (Finset.mem_univ i) hx
    rw [hall] at h
    have eq := sub_eq_zero.mp (zeroOfQ (le_antisymm h (qNonneg _)))
    rw [eq, ← he]
    exact projMem _ _
  intro i Y hy
  rw [← he] at hy
  refine Submodule.span_induction
    (p := fun Z _ => br (A i)ᴴ Z ∈ W) ?_ ?_ ?_ ?_ hy
  · exact hbase i
  · simp [br]
  · intro X Z _ _ hx hz
    change br (A i)ᴴ (X + Z) ∈ W
    rw [brAddR]
    exact W.add_mem hx hz
  · intro r X _ hx
    change br (A i)ᴴ (r • X) ∈ W
    rw [brSmulR]
    exact W.smul_mem _ hx

private lemma starClosed (W : Submodule ℂ (Mat ι))
    (hw : ∀ X ∈ W, ∀ Y ∈ W, br X Y ∈ W)
    (hn : ∀ X ∈ W, ∀ Y ∈ W, br Xᴴ Y ∈ W)
    (hc : ∀ X ∈ W, (∀ Y ∈ W, br Y X = 0) → X = 0) :
    ∀ X ∈ W, Xᴴ ∈ W := by
  classical
  let U : Submodule ℂ (Mat ι) :=
    { carrier := {X | X ∈ W ∧ Xᴴ ∈ W}
      zero_mem' := by simp
      add_mem' := by
        rintro X Y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨W.add_mem hx hy, ?_⟩
        rw [Matrix.conjTranspose_add]
        exact W.add_mem hx' hy'
      smul_mem' := by
        rintro r X ⟨hx, hx'⟩
        refine ⟨W.smul_mem r hx, ?_⟩
        rw [Matrix.conjTranspose_smul]
        exact W.smul_mem _ hx' }
  obtain ⟨s, hs, he⟩ := existsON U
  intro X hx
  have hp : proj s X ∈ U := by
    rw [← he]
    exact projMem _ _
  let R := X - proj s X
  have hr : R ∈ W := W.sub_mem hx hp.1
  have hz : R = 0 := by
    apply hc R hr
    intro Y hy
    have hb := hw Y hy R hr
    have hu : br Yᴴ (br Y R) ∈ U := by
      refine ⟨hn Y hy _ hb, ?_⟩
      rw [brStar, Matrix.conjTranspose_conjTranspose]
      exact hn _ hb Y hy
    rw [← he] at hu
    have ho : ip R (br Yᴴ (br Y R)) = 0 := residual hs X hu
    apply zeroOfQ
    rw [Q, ipBr, ho, Complex.zero_re]
  have eq : X = proj s X := sub_eq_zero.mp hz
  have hu : X ∈ U := by
    rw [eq]
    exact hp
  exact hu.2

/- A nonzero fixed vector gives a uniform lower bound for the entries. -/
private lemma fixedBound (A : Mat ι) (u : ι → ℂ) (hu : u ≠ 0)
    (he : A *ᵥ u = u) : 1 ≤ ∑ i, ∑ j, ‖A i j‖ := by
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra h
    apply hu
    funext k
    by_contra hn
    exact h ⟨k, hn⟩
  have hs : 0 < ∑ i, ‖u i‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hk)
      (Finset.single_le_sum (f := fun i => ‖u i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ k))
  by_contra h
  have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge h) hs
  rw [one_mul] at hlt
  apply hlt.not_ge
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i _
  calc
    ‖u i‖ = ‖∑ j, A i j * u j‖ :=
      (congrArg (fun z : ℂ => ‖z‖) (congrFun he i)).symm
    _ ≤ ∑ j, ‖A i j * u j‖ := norm_sum_le _ _
    _ ≤ (∑ j, ‖A i j‖) * ∑ k, ‖u k‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum ?_
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun k => ‖u k‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

private def NoAbelianIdeals (L : Type*) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∀ U : Submodule ℂ L,
    (∀ x y : L, y ∈ U → ⁅x, y⁆ ∈ U) →
    (∀ x ∈ U, ∀ y ∈ U, ⁅x, y⁆ = 0) → ∀ z ∈ U, z = 0

/- A nonzero finite-dimensional ideal contains an atom. In a semisimple
Lie algebra such an atom cannot be abelian. -/
private lemma noAbelianOfSemisimple [FiniteDimensional ℂ L]
    [LieAlgebra.IsSemisimple ℂ L] : NoAbelianIdeals L := by
  intro U hu hab z hz
  let I : LieIdeal ℂ L :=
    { __ := U
      lie_mem := by
        intro x y hy
        exact hu x y hy }
  have aux : ∀ n : ℕ, ∀ J : LieIdeal ℂ L,
      Module.finrank ℂ J.toSubmodule < n → J.toSubmodule ≤ U → J = ⊥ := by
    intro n
    induction n with
    | zero =>
      intro J hd _
      exact (Nat.not_lt_zero _ hd).elim
    | succ n ih =>
      intro J hd hju
      by_contra hne
      have ha : IsAtom J := by
        refine ⟨hne, ?_⟩
        intro K hk
        have hlt : K.toSubmodule < J.toSubmodule := by
          refine lt_of_le_not_ge ?_ ?_
          · intro x hx
            exact hk.le hx
          · intro hle
            apply hk.not_ge
            intro x hx
            exact hle hx
        exact ih K (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt)
          (Nat.le_of_lt_succ hd)) (hlt.le.trans hju)
      apply LieAlgebra.IsSemisimple.non_abelian_of_isAtom J ha
      constructor
      intro x y
      apply Subtype.ext
      exact hab (x : L) (hju x.property) (y : L) (hju y.property)
  have hi : I = ⊥ := aux _ I (Nat.lt_succ_self _) le_rfl
  have hz' : z ∈ I := hz
  rw [hi] at hz'
  simpa using hz'

private lemma centerFree (hs : NoAbelianIdeals L) (z : L)
    (hz : ∀ x : L, ⁅x, z⁆ = 0) : z = 0 := by
  let Z : Submodule ℂ L :=
    { carrier := {y | ∀ x : L, ⁅x, y⁆ = 0}
      zero_mem' := by
        intro x
        exact lie_zero x
      add_mem' := by
        intro a b ha hb x
        rw [lie_add, ha x, hb x, add_zero]
      smul_mem' := by
        intro r a ha x
        rw [lie_smul, ha x, smul_zero] }
  refine hs Z ?_ ?_ z hz
  · intro x y hy
    have h : ⁅x, y⁆ = 0 := hy x
    rw [h]
    exact Z.zero_mem
  · intro x _ y hy
    exact hy x

private def evalM (b : Module.Basis ι ℂ L) (v : Entries ι) : L →ₗ[ℂ] Mat ι where
  toFun x := ∑ i, b.repr x i • family v i
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [Finset.smul_sum, mul_smul]

private lemma evalBasis (b : Module.Basis ι ℂ L) (v : Entries ι) (i : ι) :
    evalM b v (b i) = family v i := by
  change (∑ j, b.repr (b i) j • family v j) = _
  rw [b.repr_self, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj]

private lemma evalContinuous (b : Module.Basis ι ℂ L) (x : L) :
    MC (fun v => evalM b v x) := by
  intro i j
  change Continuous (fun v : Entries ι => (∑ k, b.repr x k • family v k) i j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply sumContinuous
  intro k
  exact continuous_const.mul (mcFamily k i j)

private lemma evalChange (b : Module.Basis ι ℂ L) (v : Entries ι)
    (g h : Mat ι) (x : L) :
    evalM b (changeBasis g h v) x = g * evalM b v x * h := by
  change (∑ i, b.repr x i • (g * family v i * h)) =
    g * (∑ i, b.repr x i • family v i) * h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

private def initial (b : Module.Basis ι ℂ L) : Entries ι := fun i j k =>
  (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L (b i))) j k

private lemma evalInitial (b : Module.Basis ι ℂ L) (x : L) :
    evalM b (initial b) x = LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x) := by
  change (∑ i, b.repr x i • LinearMap.toMatrix b b (LieAlgebra.ad ℂ L (b i))) = _
  conv =>
    rhs
    rw [← b.sum_repr x]
  simp only [map_sum, map_smul]

private lemma matrixProduct (b : Module.Basis ι ℂ L) (f g : Module.End ℂ L) :
    LinearMap.toMatrix b b (f * g) = LinearMap.toMatrix b b f * LinearMap.toMatrix b b g := by
  change LinearMap.toMatrix b b (f.comp g) = _
  apply LinearMap.toMatrix_comp

private lemma changeProduct {g h : Mat ι} (hg : h * g = 1) (X Y : Mat ι) :
    (g * X * h) * (g * Y * h) = g * (X * Y) * h := by
  simp only [mul_assoc]
  rw [← mul_assoc h g (Y * h), hg, one_mul]

private lemma changeTrace {g h : Mat ι} (hg : h * g = 1) (X : Mat ι) :
    Matrix.trace (g * X * h) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm (g * X) h, ← mul_assoc, hg, one_mul]

private lemma limitEq {v w : Entries ι} (hw : w ∈ closure (orbit v))
    {f g : Entries ι → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ u ∈ orbit v, f u = g u) : f w = g w := by
  have hs : orbit v ⊆ {u | f u = g u} := fun u hu => he u hu
  exact closure_minimal hs (isClosed_eq hf hg) hw

private lemma evalLie (b : Module.Basis ι ℂ L) {w : Entries ι}
    (hw : w ∈ closure (orbit (initial b))) (x y : L) :
    evalM b w ⁅x, y⁆ = br (evalM b w x) (evalM b w y) := by
  have had : LieAlgebra.ad ℂ L ⁅x, y⁆ =
      LieAlgebra.ad ℂ L x * LieAlgebra.ad ℂ L y -
        LieAlgebra.ad ℂ L y * LieAlgebra.ad ℂ L x := by
    apply LinearMap.ext
    intro z
    change ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆
    exact eq_sub_of_add_eq (leibniz_lie x y z).symm
  have hi : evalM b (initial b) ⁅x, y⁆ =
      br (evalM b (initial b) x) (evalM b (initial b) y) := by
    simp only [evalInitial, had, map_sub, matrixProduct, br]
  apply Matrix.ext
  intro i j
  refine limitEq hw (evalContinuous b ⁅x, y⁆ i j)
    (mcBr (evalContinuous b x) (evalContinuous b y) i j) ?_
  rintro _ ⟨g, h, hg, rfl⟩
  have he : evalM b (changeBasis g h (initial b)) ⁅x, y⁆ =
      br (evalM b (changeBasis g h (initial b)) x)
        (evalM b (changeBasis g h (initial b)) y) := by
    rw [evalChange, evalChange, evalChange, hi]
    unfold br
    rw [changeProduct hg, changeProduct hg, mul_sub, sub_mul]
  exact congrArg (fun M : Mat ι => M i j) he

private lemma evalKilling (b : Module.Basis ι ℂ L) {w : Entries ι}
    (hw : w ∈ closure (orbit (initial b))) (x y : L) :
    Matrix.trace (evalM b w x * evalM b w y) = killingForm ℂ L x y := by
  refine limitEq hw (g := fun _ => killingForm ℂ L x y)
    (mcTrace (mcMul (evalContinuous b x) (evalContinuous b y))) continuous_const ?_
  rintro _ ⟨g, h, hg, rfl⟩
  rw [evalChange, evalChange, changeProduct hg, changeTrace hg,
    evalInitial, evalInitial, ← matrixProduct, killingForm_apply_apply]
  symm
  apply LinearMap.trace_eq_matrix_trace

private lemma evalOnVector (b : Module.Basis ι ℂ L) (g h : Mat ι)
    (hg : h * g = 1) (x y : L) :
    evalM b (changeBasis g h (initial b)) x *ᵥ (g *ᵥ b.equivFun y) =
      g *ᵥ b.equivFun ⁅x, y⁆ := by
  rw [evalChange, Matrix.mulVec_mulVec, mul_assoc _ h g, hg, mul_one,
    ← Matrix.mulVec_mulVec, evalInitial]
  apply congrArg (fun z : ι → ℂ => g *ᵥ z)
  apply LinearMap.toMatrix_mulVec_repr

/- For fixed y, the outputs of continuous matrix families which vanish
at w and transport y to the specified output on the orbit form an ideal.
The fixed-vector estimate excludes y itself when y is nonzero. -/
private def vanishingOutputs (b : Module.Basis ι ℂ L) (w : Entries ι) (y : L) :
    Submodule ℂ L where
  carrier := {z | ∃ F : Entries ι → Mat ι, MC F ∧ F w = 0 ∧
    ∀ g h : Mat ι, h * g = 1 →
      F (changeBasis g h (initial b)) *ᵥ (g *ᵥ b.equivFun y) = g *ᵥ b.equivFun z}
  zero_mem' := by
    refine ⟨fun _ => 0, mcConst 0, rfl, ?_⟩
    intro g h _
    simp
  add_mem' := by
    rintro z t ⟨F, hf, hfw, he⟩ ⟨G, hg, hgw, he'⟩
    refine ⟨fun u => F u + G u, fun i j => (hf i j).add (hg i j), ?_, ?_⟩
    · change F w + G w = 0
      rw [hfw, hgw, add_zero]
    · intro a c hac
      change (F (changeBasis a c (initial b)) + G (changeBasis a c (initial b))) *ᵥ
        (a *ᵥ b.equivFun y) = a *ᵥ b.equivFun (z + t)
      rw [Matrix.add_mulVec, he a c hac, he' a c hac, map_add, Matrix.mulVec_add]
  smul_mem' := by
    rintro r z ⟨F, hf, hfw, he⟩
    refine ⟨fun u => r • F u, ?_, ?_, ?_⟩
    · intro i j
      change Continuous (fun u => r * F u i j)
      exact continuous_const.mul (hf i j)
    · change r • F w = 0
      rw [hfw, smul_zero]
    · intro a c hac
      change (r • F (changeBasis a c (initial b))) *ᵥ (a *ᵥ b.equivFun y) =
        a *ᵥ b.equivFun (r • z)
      rw [Matrix.smul_mulVec, he a c hac, map_smul, Matrix.mulVec_smul]

private lemma outputsStable (b : Module.Basis ι ℂ L) (w : Entries ι) (y x z : L)
    (hz : z ∈ vanishingOutputs b w y) : ⁅x, z⁆ ∈ vanishingOutputs b w y := by
  obtain ⟨F, hf, hfw, he⟩ := hz
  refine ⟨fun u => evalM b u x * F u, mcMul (evalContinuous b x) hf, ?_, ?_⟩
  · change evalM b w x * F w = 0
    rw [hfw, mul_zero]
  · intro g h hg
    change (evalM b (changeBasis g h (initial b)) x * F (changeBasis g h (initial b))) *ᵥ
      (g *ᵥ b.equivFun y) = g *ᵥ b.equivFun ⁅x, z⁆
    rw [← Matrix.mulVec_mulVec, he g h hg, evalOnVector b g h hg x z]

private lemma notOwnOutput (b : Module.Basis ι ℂ L) {w : Entries ι}
    (hw : w ∈ closure (orbit (initial b))) (y : L) (hy : y ≠ 0) :
    y ∉ vanishingOutputs b w y := by
  rintro ⟨F, hf, hfw, he⟩
  have hc : Continuous (fun u => ∑ i, ∑ j, ‖F u i j‖) := by
    apply sumContinuous
    intro i
    apply sumContinuous
    intro j
    exact (hf i j).norm
  have hs : orbit (initial b) ⊆ {u | 1 ≤ ∑ i, ∑ j, ‖F u i j‖} := by
    rintro _ ⟨g, h, hg, rfl⟩
    have hn : g *ᵥ b.equivFun y ≠ 0 := by
      intro hh
      have ht := congrArg (fun z => h *ᵥ z) hh
      simp only [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec, Matrix.mulVec_zero] at ht
      exact hy (b.equivFun.injective (ht.trans (map_zero b.equivFun).symm))
    exact fixedBound _ _ hn (he g h hg)
  have hlim : 1 ≤ ∑ i, ∑ j, ‖F w i j‖ :=
    closure_minimal hs (isClosed_le continuous_const hc) hw
  have hz : (∑ i, ∑ j, ‖F w i j‖) = 0 := by simp [hfw]
  rw [hz] at hlim
  exact (zero_lt_one : (0 : ℝ) < 1).not_ge hlim

variable [FiniteDimensional ℂ L]

/- Every ideal contained in the limiting kernel is zero. Intersecting
with the vanishing-output ideal strictly lowers dimension and contains
the relevant bracket. Semisimplicity finishes the induction. -/
private lemma evalInjective (b : Module.Basis ι ℂ L) {w : Entries ι}
    (hw : w ∈ closure (orbit (initial b))) (hs : NoAbelianIdeals L) :
    Function.Injective (evalM b w) := by
  have aux : ∀ n : ℕ, ∀ U : Submodule ℂ L, Module.finrank ℂ U < n →
      (∀ x y : L, y ∈ U → ⁅x, y⁆ ∈ U) → U ≤ LinearMap.ker (evalM b w) →
      ∀ z ∈ U, z = 0 := by
    intro n
    induction n with
    | zero =>
      intro U hd
      exact (Nat.not_lt_zero _ hd).elim
    | succ n ih =>
      intro U hd hu hk
      refine hs U hu ?_
      intro x hx y hy
      by_cases hy0 : y = 0
      · rw [hy0, lie_zero]
      let J := U ⊓ vanishingOutputs b w y
      have hlt : J < U := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro hle
        exact notOwnOutput b hw y hy0 (hle hy).2
      have hj : Module.finrank ℂ J < n :=
        lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) (Nat.le_of_lt_succ hd)
      have hstable : ∀ a c : L, c ∈ J → ⁅a, c⁆ ∈ J := by
        intro a c hc
        exact ⟨hu a c hc.1, outputsStable b w y a c hc.2⟩
      have hxy : ⁅x, y⁆ ∈ J := by
        refine ⟨hu x y hy, ?_⟩
        exact ⟨fun u => evalM b u x, evalContinuous b x, hk hx,
          fun g h hg => evalOnVector b g h hg x y⟩
      exact ih J hj hstable (le_trans inf_le_left hk) _ hxy
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  refine aux _ (LinearMap.ker (evalM b w)) (Nat.lt_succ_self _) ?_ le_rfl x hx
  intro y z hz
  change evalM b w z = 0 at hz
  change evalM b w ⁅y, z⁆ = 0
  rw [evalLie b hw, hz]
  simp [br]

/- The limiting representation remains faithful, preserves the original
Killing pairing, and has image stable under conjugate transpose. -/
private lemma adjointRealization (b : Module.Basis ι ℂ L)
    (hs : NoAbelianIdeals L) :
    ∃ R : L →ₗ[ℂ] Mat ι, Function.Injective R ∧
      (∀ x y : L, R ⁅x, y⁆ = br (R x) (R y)) ∧
      (∀ x y : L, Matrix.trace (R x * R y) = killingForm ℂ L x y) ∧
      ∀ x : L, ∃ y : L, R y = (R x)ᴴ := by
  obtain ⟨w, hw, hm⟩ := existsMinimal (initial b)
  let R := evalM b w
  let W := LinearMap.range R
  have hinj : Function.Injective R := evalInjective b hw hs
  have hlie (x y : L) : R ⁅x, y⁆ = br (R x) (R y) := evalLie b hw x y
  have hmem (x : L) : R x ∈ W := ⟨x, rfl⟩
  have hbr : ∀ X ∈ W, ∀ Y ∈ W, br X Y ∈ W := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨⁅x, y⁆, hlie x y⟩
  have hcen : ∀ X ∈ W, (∀ Y ∈ W, br Y X = 0) → X = 0 := by
    rintro _ ⟨x, rfl⟩ hx
    have hc : x = 0 := by
      apply centerFree hs x
      intro y
      apply hinj
      rw [hlie, map_zero]
      exact hx _ (hmem y)
    rw [hc, map_zero]
  have ha (i : ι) : family w i ∈ W := ⟨b i, evalBasis b w i⟩
  have hn := adjointInvariant hm W ha hbr
  have hall : ∀ X ∈ W, ∀ Y ∈ W, br Xᴴ Y ∈ W := by
    rintro _ ⟨x, rfl⟩ Y hy
    have hsum (s : Finset ι) : br (∑ i ∈ s, b.repr x i • family w i)ᴴ Y ∈ W := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [br]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, brAddL, brSmulL]
        exact W.add_mem (W.smul_mem _ (hn i Y hy)) ih
    exact hsum Finset.univ
  have hstar := starClosed W hbr hall hcen
  exact ⟨R, hinj, hlie, evalKilling b hw, fun x => hstar _ (hmem x)⟩

/- The two projections associated with the compact conjugation are
(X - Xᴴ)/2 and (X + Xᴴ)/(2i). Both are skew-Hermitian. -/
private lemma skewParts (R : L →ₗ[ℂ] Mat ι) (x y : L) (hy : R y = (R x)ᴴ) :
    ∃ a b : L, (R a)ᴴ = -R a ∧ (R b)ᴴ = -R b ∧ x = a + Complex.I • b := by
  let r : ℂ := (2 : ℂ)⁻¹
  let s : ℂ := -(Complex.I * r)
  have hr : star r = r := by simp [r]
  have hs : star s = -s := by simp [s, r]
  have his : Complex.I * s = r := by
    unfold s
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  refine ⟨r • (x - y), s • (x + y), ?_, ?_, ?_⟩
  · rw [map_smul, map_sub, hy, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      hr, ← smul_neg, neg_sub]
  · rw [map_smul, map_add, hy, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      hs, neg_smul, add_comm (R x)ᴴ (R x)]
  · have hsum : x - y + (x + y) = x + x := by abel
    rw [smul_smul, his, ← smul_add, hsum, ← two_smul ℂ x, smul_smul]
    rw [show r * 2 = 1 from inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma skewDirect (R : L →ₗ[ℂ] Mat ι) (hinj : Function.Injective R)
    (x : L) (hx : (R x)ᴴ = -R x)
    (hi : (R (Complex.I • x))ᴴ = -R (Complex.I • x)) : x = 0 := by
  have he : (R (Complex.I • x))ᴴ = R (Complex.I • x) := by
    rw [map_smul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, hx, neg_smul, smul_neg, neg_neg]
  have h2 : (2 : ℂ) • R (Complex.I • x) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (he.symm.trans hi)
  have hz : R (Complex.I • x) = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hx0 : Complex.I • x = 0 := hinj (hz.trans (map_zero R).symm)
  exact (smul_eq_zero.mp hx0).resolve_left Complex.I_ne_zero

private lemma skewTraceReal (A B : Mat ι) (ha : Aᴴ = -A) (hb : Bᴴ = -B) :
    (Matrix.trace (A * B)).im = 0 := by
  have he : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      ha, hb, neg_mul_neg, Matrix.trace_mul_comm]
  have him := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma skewTraceNegative (A : Mat ι) (ha : Aᴴ = -A) (hn : A ≠ 0) :
    (Matrix.trace (A * A)).re < 0 := by
  have hp := qPos hn
  unfold Q ip at hp
  rw [ha, mul_neg, Matrix.trace_neg, Complex.neg_re] at hp
  exact neg_pos.mp hp

/- Restrict the given complex scalars along the usual real inclusion. -/
private abbrev realStructure (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    LieAlgebra ℝ L := by
  letI : Module ℝ L := Module.compHom L (algebraMap ℝ ℂ)
  have h (r : ℝ) (x : L) : r • x = (r : ℂ) • x := rfl
  constructor
  all_goals
    first
    | exact (inferInstance : Module ℝ L)
    | intros
      simp only [h, lie_smul, smul_lie]

/-- Associated bundles, Definition 2.34, line 1051, auxiliary Lie algebra
step for `ReductiveComplexGroup`. The first two clauses express the real direct sum
L = U ⊕ iU. The last two assert reality and strict negative definiteness
of the restriction of the original complex Killing form. -/
theorem existsCompactRealForm (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSemisimple ℂ L] :
    letI : LieAlgebra ℝ L := realStructure L
    ∃ U : LieSubalgebra ℝ L,
      (∀ z : L, ∃ x ∈ U, ∃ y ∈ U, z = x + Complex.I • y) ∧
      (∀ x ∈ U, Complex.I • x ∈ U → x = 0) ∧
      (∀ x ∈ U, ∀ y ∈ U, (killingForm ℂ L x y).im = 0) ∧
      (∀ x ∈ U, x ≠ 0 → (killingForm ℂ L x x).re < 0) := by
  letI : LieAlgebra ℝ L := realStructure L
  obtain ⟨R, hinj, hlie, hkill, hstar⟩ :=
    adjointRealization (Module.finBasis ℂ L) (noAbelianOfSemisimple (L := L))
  -- The fixed points of the compact conjugation X ↦ -Xᴴ.
  let S : Submodule ℝ L :=
    { carrier := {x | (R x)ᴴ = -R x}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change (R x)ᴴ = -R x at hx
        change (R y)ᴴ = -R y at hy
        change (R (x + y))ᴴ = -R (x + y)
        rw [map_add, Matrix.conjTranspose_add, hx, hy]
        abel
      smul_mem' := by
        intro r x hx
        change (R x)ᴴ = -R x at hx
        change (R ((r : ℂ) • x))ᴴ = -R ((r : ℂ) • x)
        rw [map_smul, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, hx, smul_neg] }
  have closedS (x y : L) (hx : x ∈ S) (hy : y ∈ S) : ⁅x, y⁆ ∈ S := by
    change (R x)ᴴ = -R x at hx
    change (R y)ᴴ = -R y at hy
    change (R ⁅x, y⁆)ᴴ = -R ⁅x, y⁆
    rw [hlie, brStar, hx, hy]
    simp only [br, neg_mul_neg]
    abel
  let U : LieSubalgebra ℝ L := ⟨S, by
    intros
    apply closedS <;> assumption⟩
  have skew (x : L) (hx : x ∈ U) : (R x)ᴴ = -R x := hx
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨y, hy⟩ := hstar z
    obtain ⟨a, b, ha, hb, he⟩ := skewParts R z y hy
    exact ⟨a, ha, b, hb, he⟩
  · intro x hx hi
    exact skewDirect R hinj x (skew x hx) (skew _ hi)
  · intro x hx y hy
    rw [← hkill]
    exact skewTraceReal (R x) (R y) (skew x hx) (skew y hy)
  · intro x hx hn
    have hne : R x ≠ 0 := fun h => hn (hinj (h.trans (map_zero R).symm))
    rw [← hkill]
    exact skewTraceNegative (R x) (skew x hx) hne

end

end NzLean.Algebra.SemisimpleCompactRealForm
