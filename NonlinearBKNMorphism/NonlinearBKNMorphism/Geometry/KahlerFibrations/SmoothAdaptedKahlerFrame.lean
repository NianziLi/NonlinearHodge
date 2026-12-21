import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveInLowDimension
noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

namespace Distributional

variable {n : ℕ}

private def normalLine (A : Bilinear n) (e v : Coord n) :=
  A v (Complex.I • e) • e - A v e • (Complex.I • e)

private def unit (A : Bilinear n) (v : Coord n) :=
  (Real.sqrt (A v (Complex.I • v)))⁻¹ • v

private def firstAxis (i : Fin n) := (Pi.single i 1 : Coord n)

private def frame (A : Bilinear n) (i : Fin n) : Coord n :=
  unit A (firstAxis i - ∑ j : Fin n, if _h : j < i then
    normalLine A (frame A j) (firstAxis i) else 0)
termination_by i.val
decreasing_by exact _h

private def remainder (A : Bilinear n) (i : Fin n) :=
  firstAxis i - ∑ j ∈ Finset.univ.filter (· < i), normalLine A (frame A j) (firstAxis i)

private theorem frame_eq (A : Bilinear n) (i : Fin n) :
    frame A i = unit A (remainder A i) := by
  rw [frame, remainder, Finset.sum_filter]
  simp only [dite_eq_ite]

private theorem triangular (A : Bilinear n) (i : Fin n) :
    remainder A i i = 1 ∧ ∀ k, i < k → frame A i k = 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hz (k : Fin n) (hk : i ≤ k) : remainder A i k = firstAxis i k := by
      unfold remainder
      rw [Pi.sub_apply, Finset.sum_apply]
      have h0 : (∑ j ∈ Finset.univ.filter (· < i),
          normalLine A (frame A j) (firstAxis i) k) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hl := (Finset.mem_filter.mp hj).2
        have he := (ih j hl).2 k (lt_of_lt_of_le hl hk)
        simp [normalLine, he]
      rw [h0, sub_zero]
    constructor
    · rw [hz i le_rfl]
      simp [firstAxis]
    · intro k hk
      rw [frame_eq, unit, Pi.smul_apply, hz k hk.le]
      simp [firstAxis, hk.ne']

private theorem remainder_nonzero (A : Bilinear n) (i : Fin n) :
    remainder A i ≠ 0 := by
  intro h
  have ht := (triangular A i).1
  rw [h, Pi.zero_apply] at ht
  exact zero_ne_one ht

private theorem skew_at {A : Bilinear n} (h : ∀ a, A a a = 0) (x y : Coord n) :
    A y x = - A x y := by
  have hs := h (x + y)
  simp only [map_add, add_apply, h, zero_add, add_zero] at hs
  exact eq_neg_of_add_eq_zero_left hs

private theorem unit_normalized {A : Bilinear n}
    (hp : ∀ v, v ≠ 0 → 0 < A v (Complex.I • v)) (v : Coord n) (hv : v ≠ 0) :
    A (unit A v) (Complex.I • unit A v) = 1 := by
  have hpos := hp v hv
  unfold unit
  rw [smul_comm Complex.I]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private theorem pair_sym {A : Bilinear n} (h : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b)
    (x y : Coord n) : A y (Complex.I • x) = A x (Complex.I • y) := by
  have ht := hJ y (Complex.I • x)
  rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg,
    skew_at h x (Complex.I • y), neg_neg] at ht
  exact ht.symm

private theorem frame_orth {A : Bilinear n} (h : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b)
    (hp : ∀ v, v ≠ 0 → 0 < A v (Complex.I • v)) (i : Fin n) :
    ∀ j ≤ i, A (frame A i) (Complex.I • frame A j) = (if i = j then 1 else 0) ∧
      A (frame A i) (frame A j) = 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro j hj
    rcases hj.eq_or_lt with hje | hjl
    · subst j
      rw [ite_eq_left rfl, frame_eq A i]
      exact ⟨unit_normalized hp _ (remainder_nonzero A i), h _⟩
    have H (k : Fin n) (hk : k < i) :
        A (frame A k) (Complex.I • frame A j) = (if k = j then 1 else 0) ∧
        A (frame A k) (frame A j) = 0 := by
      rcases le_total j k with hle | hle
      · exact ih k hk j hle
      · obtain ⟨ha,hb⟩ := ih j hjl k hle
        rw [pair_sym h hJ (frame A j), skew_at h (frame A j), ha, hb, neg_zero]
        simp [eq_comm]
    let t := Finset.univ.filter (· < i)
    have hjt : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hjl⟩
    have proj1 :
        (∑ k ∈ t, A (normalLine A (frame A k) (firstAxis i)) (Complex.I • frame A j)) =
          A (firstAxis i) (Complex.I • frame A j) := by
      calc
        _ = ∑ k ∈ t, if k = j then A (firstAxis i) (Complex.I • frame A j) else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          obtain ⟨ha,hb⟩ := H k (Finset.mem_filter.mp hk).2
          simp only [normalLine, map_sub, map_smul, sub_apply, smul_apply, hJ, ha, hb, smul_eq_mul]
          by_cases hk : k = j <;> simp [hk]
        _ = _ := by simp [hjt]
    have proj2 :
        (∑ k ∈ t, A (normalLine A (frame A k) (firstAxis i)) (frame A j)) =
          A (firstAxis i) (frame A j) := by
      calc
        _ = ∑ k ∈ t, if k = j then A (firstAxis i) (frame A j) else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          obtain ⟨ha,hb⟩ := H k (Finset.mem_filter.mp hk).2
          have hr : A (Complex.I • frame A k) (frame A j) =
              -A (frame A k) (Complex.I • frame A j) := by
            rw [skew_at h, pair_sym h hJ (frame A k)]
          simp only [normalLine, map_sub, map_smul, sub_apply, smul_apply, hr, ha, hb, smul_eq_mul]
          by_cases hk : k = j <;> simp [hk]
        _ = _ := by simp [hjt]
    rw [ite_eq_right hjl.ne', frame_eq A i, unit, map_smul A, smul_apply, smul_apply]
    unfold remainder
    unfold t at proj1 proj2
    simp only [map_sub, sub_apply, map_sum, sum_apply, proj1, proj2, sub_self, smul_zero, and_self]

private theorem span_frame {A : Bilinear n} (h : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b)
    (e : Fin n → Coord n) (ha : ∀ i j, A (e i) (Complex.I • e j) =
      if i = j then (1 : ℝ) else 0)
    (hb : ∀ i j, A (e i) (e j) = 0) (x : Coord n) :
    ∃ a b : Fin n → ℝ, x = ∑ i, (a i • e i + b i • (Complex.I • e i)) := by
  let C : Coord n →ₗ[ℝ] (Fin n × Bool → ℝ) :=
    { toFun := fun y i => if i.2 then -A y (e i.1) else A y (Complex.I • e i.1)
      map_add' := by
        intro x y
        funext i
        simp only [map_add, add_apply, Pi.add_apply]
        split <;> ring
      map_smul' := by
        intro a y
        funext i
        simp only [map_smul, smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split <;> ring }
  let T := fun a : Fin n × Bool → ℝ =>
    ∑ i, (a (i,false) • e i + a (i,true) • (Complex.I • e i))
  have hs (a : Fin n × Bool → ℝ) : C (T a) = a := by
    funext ⟨i,b⟩
    have h' (j : Fin n) : A (Complex.I • e j) (e i) = -A (e i) (Complex.I • e j) :=
      skew_at h _ _
    change (if b then -A (T a) (e i) else A (T a) (Complex.I • e i)) = a (i,b)
    cases b <;> simp [T, map_sum, sum_apply, hJ, h', ha, hb]
  have hC : Function.Surjective C := fun a => ⟨T a,hs a⟩
  let b := (realFrame n).equivFun.symm
  have hi : Function.Injective (b.toLinearMap.comp C) :=
    (LinearMap.injective_iff_surjective).mpr (b.surjective.comp hC)
  refine ⟨fun i => C x (i,false),fun i => C x (i,true), hi ?_⟩
  change b (C x) = b (C (T (C x)))
  rw [hs]

private theorem frame_adapted {A : Bilinear n} (h : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b)
    (hp : ∀ v, v ≠ 0 → 0 < A v (Complex.I • v)) : Adapted A (frame A) := by
  have hs (i j : Fin n) :
      A (frame A i) (Complex.I • frame A j) = (if i = j then 1 else 0) ∧
      A (frame A i) (frame A j) = 0 := by
    rcases le_total j i with hij | hij
    · exact frame_orth h hJ hp i j hij
    · obtain ⟨ha,hb⟩ := frame_orth h hJ hp j i hij
      rw [pair_sym h hJ (frame A j), skew_at h (frame A j), ha, hb, neg_zero]
      simp [eq_comm]
  have ha := fun i j => (hs i j).1
  have hb := fun i j => (hs i j).2
  exact ⟨ha,hb,span_frame h hJ _ ha hb⟩

private theorem frame_smooth {B : Coord n → Bilinear n} {x : Coord n}
    (hs : ContDiffAt ℝ ∞ B x)
    (hp : ∀ v, v ≠ 0 → 0 < B x v (Complex.I • v)) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun z => frame (B z) i) x := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hr : ContDiffAt ℝ ∞ (fun z => remainder (B z) i) x := by
      unfold remainder
      refine contDiffAt_const.sub (ContDiffAt.sum ?_)
      intro j hj
      have hf := ih j (Finset.mem_filter.mp hj).2
      have hj' := hf.const_smul Complex.I
      exact (((hs.clm_apply contDiffAt_const).clm_apply hj').smul hf).sub
        (((hs.clm_apply contDiffAt_const).clm_apply hf).smul hj')
    have hd := (hs.clm_apply hr).clm_apply (hr.const_smul Complex.I)
    have hq := hp (remainder (B x) i) (remainder_nonzero _ _)
    simp_rw [frame_eq _ i]
    exact ((hd.sqrt hq.ne').inv (Real.sqrt_pos.mpr hq).ne').smul hr

/-- A triangular real Gram–Schmidt process on the holomorphic coordinate
vectors, removing both the real and imaginary directions of every
preceding line, gives a smooth adapted frame on the entire chart. -/
theorem smoothAdaptedChartFrame {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] {om : Forms n Y}
    (ho : Kahler om) (c : Patch n Y) :
    ∃ e : Coord n → Fin n → Coord n,
      (∀ i, ContDiffOn ℝ ∞ (fun z => e z i) c.dom) ∧
      ∀ z ∈ c.dom, Adapted (om c z) (e z) := by
  refine ⟨fun z => frame (om c z),?_,?_⟩
  · intro i z hz
    exact (frame_smooth ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hz))
      ((ho.1 c).2.2 z hz).2.2.1 i).contDiffWithinAt
  · intro z hz
    have ha := (ho.1 c).2.2 z hz
    exact frame_adapted ha.1 ha.2.1 ha.2.2.1

end Distributional

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

end
