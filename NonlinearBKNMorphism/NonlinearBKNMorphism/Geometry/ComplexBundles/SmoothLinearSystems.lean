import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothVerticalAndBaseFrames
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
open Filter
open scoped Manifold ContDiff Topology BigOperators

namespace ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

/- Li–Sheng, arXiv:2602.13838v3, §2, Lemma 2.4.
The local calculation uses real smoothness, including for complex matrices.
Elimination recovers the coordinates of a smooth vector in a moving
independent family without assuming smoothness of its inverse. -/

abbrev Column (m : ℕ) := Fin m → ℂ
abbrev TotalCoords (m n : ℕ) := (Column m × Column m) × (Column n × Column n)
abbrev QuotCoords (m n : ℕ) := Column m × (Column n × Column n)

section Calculus

variable {E : Type*} {H : Type*} {X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {C : Type*} {W : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev SmoothValueAt (I : ModelWithCorners ℝ E H) (f : X → C) (x : X) :=
  ContMDiffAt I 𝓘(ℝ, C) ∞ f x

variable {I : ModelWithCorners ℝ E H} {x : X}
  [FiniteDimensional ℝ C] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem linearAt (L : C →ₗ[ℝ] W) {f : X → C} (hf : SmoothValueAt I f x) :
    SmoothValueAt I (fun y => L (f y)) x := by
  let T : C →L[ℝ] W := ⟨L, L.continuous_of_finiteDimensional⟩
  have ht : ContMDiffAt 𝓘(ℝ, C) 𝓘(ℝ, W) ∞ T (f x) :=
    contMDiffAt_iff_contDiffAt.mpr T.contDiff.contDiffAt
  exact ht.comp x hf

theorem smoothPair_iff {f : X → C × W} :
    SmoothValueAt I f x ↔
      SmoothValueAt I (fun y => (f y).1) x ∧
      SmoothValueAt I (fun y => (f y).2) x := by
  constructor
  · intro h
    exact ⟨linearAt (LinearMap.fst ℝ C W) h, linearAt (LinearMap.snd ℝ C W) h⟩
  · rintro ⟨h₁, h₂⟩
    have e : f = fun y => (LinearMap.inl ℝ C W) (f y).1 +
        (LinearMap.inr ℝ C W) (f y).2 := by
      funext y
      exact Prod.ext (add_zero (f y).1).symm (zero_add (f y).2).symm
    rw [e]
    exact (linearAt (LinearMap.inl ℝ C W) h₁).add
      (linearAt (LinearMap.inr ℝ C W) h₂)

theorem smoothScaleAt {a : X → ℝ} {f : X → C}
    (ha : SmoothValueAt I a x) (hf : SmoothValueAt I f x) :
    SmoothValueAt I (fun y => a y • f y) x := by
  have hp : SmoothValueAt I (fun y => (a y, f y)) x :=
    smoothPair_iff.mpr ⟨ha, hf⟩
  have h : ContDiff ℝ ∞ (fun p : ℝ × C => p.1 • p.2) :=
    contDiff_fst.smul contDiff_snd
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × C) 𝓘(ℝ, C) ∞
      (fun p : ℝ × C => p.1 • p.2) (a x, f x) :=
    contMDiffAt_iff_contDiffAt.mpr h.contDiffAt
  exact hs.comp x hp

private theorem smoothMulAt {a b : X → ℝ} (ha : SmoothValueAt I a x)
    (hb : SmoothValueAt I b x) : SmoothValueAt I (fun y => a y * b y) x :=
  smoothScaleAt ha hb

omit [FiniteDimensional ℝ C] in
theorem smoothSumAt {ι : Type*} (s : Finset ι) (a : ι → X → C)
    (ha : ∀ i ∈ s, SmoothValueAt I (a i) x) :
    SmoothValueAt I (fun y => ∑ i ∈ s, a i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contMDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih (fun j hj => ha j (by simp [hj])))

/-- Eliminate a pivot in a matrix whose value at the center is the identity.
Multiplying the other rows by the pivot avoids divisions in the induction. -/
private theorem solveRows {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → X → ℝ) (M : ι → ι → X → ℝ)
    (hm : ∀ i j, SmoothValueAt I (M i j) x)
    (hid : ∀ i ∈ s, ∀ j ∈ s, M i j x = if i = j then 1 else 0)
    (hr : ∀ i ∈ s, SmoothValueAt I (fun y => ∑ j ∈ s, M i j y * p j y) x) :
    ∀ i ∈ s, SmoothValueAt I (p i) x := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    intro i hi
    simp at hi
  | @insert i s hi ih =>
    have hi' : i ∈ insert i s := by simp
    have sub (j : ι) (hj : j ∈ s) : j ∈ insert i s := by simp [hj]
    have hone : M i i x = 1 := by
      rw [hid i hi' i hi', ite_eq_left rfl]
    let R (j k : ι) (y : X) := M i i y * M j k y - M j i y * M i k y
    have hs (j k : ι) : SmoothValueAt I (R j k) x :=
      (smoothMulAt (hm i i) (hm j k)).sub (smoothMulAt (hm j i) (hm i k))
    have he (j : ι) (hj : j ∈ s) (k : ι) (hk : k ∈ s) :
        R j k x = if j = k then 1 else 0 := by
      have hne : i ≠ k := fun h => hi (h.symm ▸ hk)
      have hz : M i k x = 0 := by
        rw [hid i hi' k (sub k hk), ite_eq_right hne]
      change M i i x * M j k x - M j i x * M i k x = _
      rw [hone, hz, mul_zero, sub_zero, one_mul, hid j (sub j hj) k (sub k hk)]
    have ht (j : ι) (hj : j ∈ s) :
        SmoothValueAt I (fun y => ∑ k ∈ s, R j k y * p k y) x := by
      have e : (fun y => ∑ k ∈ s, R j k y * p k y) =
          (fun y => M i i y * (∑ k ∈ insert i s, M j k y * p k y) -
            M j i y * (∑ k ∈ insert i s, M i k y * p k y)) := by
        funext y
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_insert hi, mul_left_comm (M i i y) (M j i y) (p i y),
          sub_self, zero_add]
        simp only [R, sub_mul, mul_assoc]
      rw [e]
      exact (smoothMulAt (hm i i) (hr j (sub j hj))).sub
        (smoothMulAt (hm j i) (hr i hi'))
    have hrest := ih R hs he ht
    have hsum := smoothSumAt s (fun j y => M i j y * p j y)
      (fun j hj => smoothMulAt (hm i j) (hrest j hj))
    have hprod : SmoothValueAt I (fun y => M i i y * p i y) x := by
      have e : (fun y => M i i y * p i y) =
          (fun y => (∑ k ∈ insert i s, M i k y * p k y) -
            (∑ j ∈ s, M i j y * p j y)) := by
        funext y
        rw [Finset.sum_insert hi, add_sub_cancel_right]
      rw [e]
      exact (hr i hi').sub hsum
    have hn : M i i x ≠ 0 := by rw [hone]; exact one_ne_zero
    have hinv : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => r⁻¹) (M i i x) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.inv hn)
    have hiInv : SmoothValueAt I (fun y => (M i i y)⁻¹) x :=
      hinv.comp x (hm i i)
    have hp : SmoothValueAt I (p i) x := by
      apply (smoothMulAt hiInv hprod).congr_of_eventuallyEq
      filter_upwards [(hm i i).continuousAt.eventually_ne hn] with y hy
      simp only [← mul_assoc, inv_mul_cancel₀ hy, one_mul]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hp
    · exact hrest j hj

theorem smoothEvaluationAt (A : X → C →ₗ[ℝ] W)
    (ha : ∀ c, SmoothValueAt I (fun y => A y c) x)
    {v : X → C} (hv : SmoothValueAt I v x) :
    SmoothValueAt I (fun y => A y (v y)) x := by
  let b := Module.finBasis ℝ C
  have e : (fun y => A y (v y)) =
      (fun y => ∑ i, b.repr (v y) i • A y (b i)) := by
    funext y
    have h := congrArg (A y) (b.sum_repr (v y))
    simp only [map_sum, map_smul] at h
    exact h.symm
  rw [e]
  exact smoothSumAt Finset.univ (fun i y => b.repr (v y) i • A y (b i))
    (fun i _ => smoothScaleAt (linearAt (b.coord i) hv) (ha (b i)))

/-- A moving injective linear system detects smoothness of its coefficients. -/
theorem smoothSystemAt (A : X → C →ₗ[ℝ] W)
    (ha : ∀ c, SmoothValueAt I (fun y => A y c) x)
    (hi : Function.Injective (A x)) (v : X → C) :
    SmoothValueAt I (fun y => A y (v y)) x ↔ SmoothValueAt I v x := by
  constructor
  · intro hv
    have hleft : ∃ L : W →ₗ[ℝ] C, L.comp (A x) = LinearMap.id := by
      apply LinearMap.exists_leftInverse_of_injective
      exact LinearMap.ker_eq_bot.mpr hi
    obtain ⟨L, hL⟩ := hleft
    have hl (c : C) : L (A x c) = c := DFunLike.congr_fun hL c
    let b := Module.finBasis ℝ C
    let r (i : Fin (Module.finrank ℝ C)) := (b.coord i).comp L
    let p (i : Fin (Module.finrank ℝ C)) (y : X) := b.repr (v y) i
    let M (i j : Fin (Module.finrank ℝ C)) (y : X) := r i (A y (b j))
    have hm (i j : Fin (Module.finrank ℝ C)) : SmoothValueAt I (M i j) x :=
      linearAt (r i) (ha (b j))
    have hid (i j : Fin (Module.finrank ℝ C)) :
        M i j x = if i = j then 1 else 0 := by
      change b.repr (L (A x (b j))) i = _
      rw [hl, b.repr_self]
      simp only [Finsupp.single_apply, eq_comm]
    have hr (i : Fin (Module.finrank ℝ C)) :
        SmoothValueAt I (fun y => ∑ j, M i j y * p j y) x := by
      have e : (fun y => ∑ j, M i j y * p j y) =
          (fun y => r i (A y (v y))) := by
        funext y
        have h := congrArg (fun c : C => r i (A y c)) (b.sum_repr (v y))
        simp only [map_sum, map_smul, smul_eq_mul] at h
        calc
          _ = ∑ j, p j y * M i j y :=
            Finset.sum_congr rfl (fun j _ => mul_comm _ _)
          _ = _ := h
      rw [e]
      exact linearAt (r i) hv
    have hp := solveRows Finset.univ p M hm (fun i _ j _ => hid i j)
      (fun i _ => hr i)
    have hs := smoothSumAt Finset.univ (fun i y => p i y • b i)
      (fun i h => smoothScaleAt (hp i h) contMDiffAt_const)
    simpa only [p, b.sum_repr] using hs
  · exact smoothEvaluationAt A ha

end Calculus

section Matrices

variable {E : Type*} {H : Type*} {X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} {x : X}
  {C : Type*} {W : Type*}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
  [IsScalarTower ℝ ℂ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

/-- Smoothness of the fiber component of the local total-space map.
Its base component is the identity. -/
def JointAt (I : ModelWithCorners ℝ E H) (A : X → C →ₗ[ℂ] W) (x : X) : Prop :=
  ∀ c : C, ContMDiffAt (I.prod 𝓘(ℝ, C)) 𝓘(ℝ, W) ∞
    (fun p : X × C => A p.1 p.2) (x, c)

theorem jointAt_iff {A : X → C →ₗ[ℂ] W} :
    JointAt I A x ↔ ∀ c, SmoothValueAt I (fun y => A y c) x := by
  constructor
  · intro h c
    have hp : ContMDiffAt I (I.prod 𝓘(ℝ, C)) ∞ (fun y : X => (y, c)) x :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact (h c).comp x hp
  · intro h c
    have hf : ContMDiffAt (I.prod 𝓘(ℝ, C)) I ∞
        (Prod.fst : X × C → X) (x, c) := contMDiffAt_fst
    have hs : SmoothValueAt (I.prod 𝓘(ℝ, C)) (Prod.snd : X × C → C) (x, c) :=
      contMDiffAt_snd
    exact smoothEvaluationAt (fun p : X × C => (A p.1).restrictScalars ℝ)
      (fun z => (h z).comp (x, c) hf) hs

theorem joint_apply {A : X → C →ₗ[ℂ] W} (ha : JointAt I A x)
    {v : X → C} (hv : SmoothValueAt I v x) :
    SmoothValueAt I (fun y => A y (v y)) x :=
  smoothEvaluationAt (fun y => (A y).restrictScalars ℝ) (jointAt_iff.mp ha) hv

variable {m n r : ℕ}

def unitColumn (i : Fin m) : Column m := fun j => if j = i then 1 else 0

theorem column_expansion (c : Column m) : (∑ i, c i • unitColumn i) = c := by
  funext j
  simp [Finset.sum_apply, unitColumn, Pi.smul_apply, smul_eq_mul, mul_ite]

theorem smoothColumn_iff {f : X → Column m} :
    SmoothValueAt I f x ↔ ∀ i, SmoothValueAt I (fun y => f y i) x := by
  constructor
  · intro h i
    exact linearAt (LinearMap.proj i : Column m →ₗ[ℝ] ℂ) h
  · intro h
    have ht (i : Fin m) : SmoothValueAt I (fun y => f y i • unitColumn i) x :=
      linearAt (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (unitColumn i)).restrictScalars ℝ)
        (h i)
    have hs := smoothSumAt Finset.univ (fun i y => f y i • unitColumn i)
      (fun i _ => ht i)
    simpa only [column_expansion] using hs

theorem jointAt_columns {A : X → Column r →ₗ[ℂ] C} :
    JointAt I A x ↔ ∀ j, SmoothValueAt I (fun y => A y (unitColumn j)) x := by
  rw [jointAt_iff]
  constructor
  · exact fun h j => h (unitColumn j)
  · intro h c
    have e : (fun y => A y c) =
        (fun y => ∑ j, c j • A y (unitColumn j)) := by
      funext y
      have he := congrArg (A y) (column_expansion c)
      simp only [map_sum, map_smul] at he
      exact he.symm
    rw [e]
    apply smoothSumAt Finset.univ (fun j y => c j • A y (unitColumn j))
    intro j _
    exact linearAt ((c j • (LinearMap.id : C →ₗ[ℂ] C)).restrictScalars ℝ) (h j)

/-- Entries of the surviving blocks in the order k, h-left, h-right. -/
def MatrixAt (I : ModelWithCorners ℝ E H)
    (A : X → Column r →ₗ[ℂ] QuotCoords m n) (x : X) : Prop :=
  ∀ j : Fin r,
    (∀ i : Fin m, SmoothValueAt I (fun y => (A y (unitColumn j)).1 i) x) ∧
    (∀ i : Fin n, SmoothValueAt I (fun y => (A y (unitColumn j)).2.1 i) x) ∧
    (∀ i : Fin n, SmoothValueAt I (fun y => (A y (unitColumn j)).2.2 i) x)

theorem jointAt_iff_entries {A : X → Column r →ₗ[ℂ] QuotCoords m n} :
    JointAt I A x ↔ MatrixAt I A x := by
  rw [jointAt_columns]
  unfold MatrixAt
  apply forall_congr'
  intro j
  exact (smoothPair_iff (I := I) (x := x)
    (f := fun y => A y (unitColumn j))).trans
      (and_congr smoothColumn_iff
        (smoothPair_iff.trans (and_congr smoothColumn_iff smoothColumn_iff)))

end Matrices
end ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
end
