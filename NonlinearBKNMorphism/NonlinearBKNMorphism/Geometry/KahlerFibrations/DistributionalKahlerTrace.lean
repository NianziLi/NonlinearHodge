import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveInLowDimension
noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

namespace Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

abbrev Idx (n : ℕ) := Fin n × Bool

def delta (i : Idx n) : Coord n →L[ℝ] ℝ :=
  ((realFrame n).coord i).toContinuousLinearMap

private lemma decomp (a : Coord n) :
    ∑ i, delta i a • realFrame n i = a :=
  (realFrame n).sum_repr a

private lemma skewPair {B : Bilinear n} (h : ∀ a, B a a = 0) (x y : Coord n) :
    B y x = - B x y := by
  have hs := h (x + y)
  simp only [map_add, add_apply, h, zero_add, add_zero] at hs
  exact eq_neg_of_add_eq_zero_left hs

theorem kahler_invertible {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) : (om c z).IsInvertible := by
  let A := om c z
  have hi : Function.Injective A.toLinearMap := by
    intro x y he
    change A x = A y at he
    by_contra hn
    have hh : 0 < A (x-y) (Complex.I • (x-y)) :=
      ((ho.1 c).2.2 z hz).2.2.1 _ (sub_ne_zero.mpr hn)
    rw [map_sub, he, sub_self] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  let b := realFrame n
  let sample : (Coord n →L[ℝ] ℝ) →ₗ[ℝ] (Idx n → ℝ) :=
    { toFun := fun p i => p (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := b.equivFun.symm.toLinearMap.comp sample
  have hL : Function.Injective L := by
    intro p q h
    have hv : sample p = sample q := b.equivFun.symm.injective h
    have he : p.toLinearMap = q.toLinearMap := by
      apply b.ext
      intro i
      exact congrFun hv i
    exact ContinuousLinearMap.ext (fun v => DFunLike.congr_fun he v)
  have hsL : Function.Surjective (L.comp A.toLinearMap) := by
    rw [← LinearMap.injective_iff_surjective]
    exact hL.comp hi
  have hs : Function.Surjective A.toLinearMap := by
    intro p
    obtain ⟨v, hv⟩ := hsL (L p)
    exact ⟨v, hL hv⟩
  let e := LinearEquiv.ofBijective A.toLinearMap ⟨hi, hs⟩
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

private lemma inversePair (A : Bilinear n) (h : A.IsInvertible)
    (p : Coord n →L[ℝ] ℝ) : A (ContinuousLinearMap.inverse A p) = p := by
  rcases h with ⟨e, rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply p

private lemma frame_decomp {A : Bilinear n}
    (hA : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b)
    {e : Fin n → Coord n} (he : Adapted A e) (x : Coord n) :
    x = ∑ j, (A x (Complex.I • e j) • e j - A x (e j) • (Complex.I • e j)) := by
  obtain ⟨a,b,hx⟩ := he.2.2 x
  have ha (j : Fin n) : A x (Complex.I • e j) = a j := by
    rw [hx, map_sum, sum_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hJ, he.1, he.2.1]
    simp
  have hb (j : Fin n) : A x (e j) = - b j := by
    rw [hx, map_sum, sum_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      skewPair hA (e j), he.1, he.2.1]
    simp
  simp only [ha, hb, neg_smul, sub_neg_eq_add, hx.symm]

def contractionCoeff (A : Bilinear n) (ij : Idx n × Idx n) : ℝ :=
  (2 : ℝ)⁻¹ * delta ij.2 (ContinuousLinearMap.inverse A (delta ij.1))

theorem contractionCoeff_smooth {om : Forms n Y} (ho : Kahler om)
    (c : Patch n Y) (ij : Idx n × Idx n) {z : Coord n} (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun x => contractionCoeff (om c x) ij) z := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (om c z) :=
    (kahler_invertible ho c hz).contDiffAt_map_inverse
  have ht := (hi.comp z ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hz))).clm_apply
    (contDiffAt_const (c := delta ij.1))
  exact contDiffAt_const.mul ((delta ij.2).contDiff.contDiffAt.comp z ht)

private theorem contraction_in_frame {A B : Bilinear n}
    (hA : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b)
    (hi : A.IsInvertible) (hB : ∀ a, B a a = 0)
    {e : Fin n → Coord n} (he : Adapted A e) :
    (∑ i : Idx n, B (ContinuousLinearMap.inverse A (delta i)) (realFrame n i)) =
      2 * ∑ j, B (e j) (Complex.I • e j) := by
  have h (i : Idx n) :
      B (ContinuousLinearMap.inverse A (delta i)) (realFrame n i) =
      ∑ j, (delta i (Complex.I • e j) * B (e j) (realFrame n i) -
        delta i (e j) * B (Complex.I • e j) (realFrame n i)) := by
    rw [frame_decomp hA hJ he (ContinuousLinearMap.inverse A (delta i)),
      inversePair A hi, map_sum, sum_apply]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  have hd (x y : Coord n) : ∑ i, delta i y * B x (realFrame n i) = B x y := by
    have ht := congrArg (B x) (decomp y)
    simpa only [map_sum, map_smul, smul_eq_mul] using ht
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib, hd, hd, skewPair hB (e j)]
  ring

/-- Inverse symplectic matrix formula in the fixed real coordinate basis.
The factor of one half compensates for summing both orientations. -/
theorem contraction_formula {om : Forms n Y} (ho : Kahler om)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    (B : Bilinear n) (hB : ∀ a, B a a = 0) {e : Fin n → Coord n}
    (he : Adapted (om c z) e) :
    (∑ ij, contractionCoeff (om c z) ij * B (realFrame n ij.2) (realFrame n ij.1)) =
      ∑ j, B (e j) (Complex.I • e j) := by
  have ha := (ho.1 c).2.2 z hz
  have hf := contraction_in_frame ha.1 ha.2.1 (kahler_invertible ho c hz) hB he
  have hd (x y : Coord n) : ∑ i, delta i x * B (realFrame n i) y = B x y := by
    have ht := congrArg (fun v => B v y) (decomp x)
    simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] using ht
  rw [Fintype.sum_prod_type]
  simp only [contractionCoeff, mul_assoc, ← Finset.mul_sum, hd]
  rw [hf]
  ring

theorem Test.mul_contraction {c : Patch n Y} {φ : Coord n → ℝ} (hφ : Test c φ)
    {om : Forms n Y} (ho : Kahler om) (ij : Idx n × Idx n) :
    Test c (fun z => φ z * contractionCoeff (om c z) ij) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hφ.2.1.mul_right, tsupport_mul_subset_left.trans hφ.2.2⟩
  intro z
  by_cases hz : z ∈ c.dom
  · exact hφ.1.contDiffAt.mul (contractionCoeff_smooth ho c ij hz)
  · have hz' : z ∉ tsupport φ := fun hx => hz (hφ.2.2 hx)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz'] with t ht
    simp [image_eq_zero_of_notMem_tsupport ht]

/-- For the Kähler form of the manifold, primitive vanishing is detected in
each chart by an explicit, smooth row of the inverse symplectic matrix. -/
theorem Primitive.contraction {om : Forms n Y} {u : OneForm n Y}
    (h : Primitive om u) (ho : Kahler om) (c : Patch n Y)
    (φ : Coord n → ℝ) (hφ : Test c φ) :
    (∑ ij : Idx n × Idx n, ext (u c) (realFrame n ij.2) (realFrame n ij.1)
      (fun z => φ z * contractionCoeff (om c z) ij)) = 0 := by
  let T := Idx n × Idx n
  let f : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  rw [← Equiv.sum_comp f]
  refine h c φ hφ _ (fun k => realFrame n (f k).2) (fun k => realFrame n (f k).1)
    (fun k z => φ z * contractionCoeff (om c z) (f k)) (fun k => hφ.mul_contraction ho _) ?_
  intro z hz e he B hB
  simp only [mul_assoc, ← Finset.mul_sum]
  apply congrArg (φ z * ·)
  exact (Equiv.sum_comp f (fun ij => contractionCoeff (om c z) ij *
    B (realFrame n ij.2) (realFrame n ij.1))).trans (contraction_formula ho c hz B hB he)

end Distributional

namespace Distributional

/-- The explicit scalar trace row and its action on distributional derivatives. -/
theorem weakTraceCoordinates {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
    {om : Forms n Y} (ho : Kahler om) (c : Patch n Y) :
    (∀ ij, ContDiffOn ℝ ∞ (fun x => contractionCoeff (om c x) ij) c.dom) ∧
    (∀ z ∈ c.dom, ∀ B : Bilinear n, (∀ a, B a a = 0) → ∀ e, Adapted (om c z) e →
      (∑ ij, contractionCoeff (om c z) ij * B (realFrame n ij.2) (realFrame n ij.1)) =
        ∑ j, B (e j) (Complex.I • e j)) ∧
    (∀ u : OneForm n Y, Primitive om u → ∀ φ, Test c φ →
      (∑ ij : Idx n × Idx n, ext (u c) (realFrame n ij.2) (realFrame n ij.1)
        (fun z => φ z * contractionCoeff (om c z) ij)) = 0) := by
  exact ⟨fun ij _ hz => (contractionCoeff_smooth ho c ij hz).contDiffWithinAt,
    fun _ hz B hB _ he => contraction_formula ho c hz B hB he,
    fun _ h φ hφ => h.contraction ho c φ hφ⟩

end Distributional

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

end
