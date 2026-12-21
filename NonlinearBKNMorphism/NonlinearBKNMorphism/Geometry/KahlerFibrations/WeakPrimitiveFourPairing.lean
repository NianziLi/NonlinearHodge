import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveFourCoefficients
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothAdaptedKahlerFrame

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

private lemma pair_skew {B : Bilinear n} (h : ∀ a, B a a = 0) (x y : Coord n) :
    B y x = - B x y := by
  have hs := h (x + y)
  simp only [map_add, add_apply, h, zero_add, add_zero] at hs
  exact eq_neg_of_add_eq_zero_left hs

private lemma expansion {A : Bilinear n} (hA : ∀ a, A a a = 0)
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
      pair_skew hA (e j), he.1, he.2.1]
    simp
  simp only [ha, hb, neg_smul, sub_neg_eq_add, hx.symm]

private lemma J_sq (x : Coord n) : Complex.I • Complex.I • x = -x := by
  rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul]

/-- Evaluation of the inverse symplectic tensor on an arbitrary bilinear form. -/
private lemma eval_poisson {A : Bilinear n} (hA : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b) (hi : A.IsInvertible)
    {e : Fin n → Coord n} (he : Adapted A e) (B : Bilinear n) :
    (∑ i : Idx n, ∑ j : Idx n, poisson A i j * B (realFrame n i) (realFrame n j)) =
    ∑ i : Idx n, B (basisVector e i) (Complex.I • basisVector e i) := by
  have hd (v : Coord n) : ∑ i, delta i v • realFrame n i = v := (realFrame n).sum_repr v
  have hd₁ (v y : Coord n) : ∑ i, delta i v * B (realFrame n i) y = B v y := by
    simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      using congrArg (fun x => B x y) (hd v)
  have hd₂ (x v : Coord n) : ∑ i, delta i v * B x (realFrame n i) = B x v := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (B x) (hd v)
  have hp (p : Coord n →L[ℝ] ℝ) : A (ContinuousLinearMap.inverse A p) = p := by
    rcases hi with ⟨f, rfl⟩
    rw [ContinuousLinearMap.inverse_equiv]
    exact f.apply_symm_apply p
  have h (i : Idx n) :
      B (ContinuousLinearMap.inverse A (delta i)) (realFrame n i) =
      ∑ j, (delta i (Complex.I • e j) * B (e j) (realFrame n i) -
        delta i (e j) * B (Complex.I • e j) (realFrame n i)) := by
    rw [expansion hA hJ he (ContinuousLinearMap.inverse A (delta i)),
      hp, map_sum, sum_apply]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [poisson, hd₁, h]
  rw [Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib, hd₂, hd₂]
  simp [basisVector, twist, J_sq, sub_eq_add_neg, add_comm]

private lemma eval_poisson_prod {A : Bilinear n} (hA : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b) (hi : A.IsInvertible)
    {e : Fin n → Coord n} (he : Adapted A e) (u v : Coord n →L[ℝ] ℝ) :
    (∑ i : Idx n, ∑ j : Idx n, poisson A i j * (u (realFrame n i) * v (realFrame n j))) =
    ∑ i : Idx n, u (basisVector e i) * v (Complex.I • basisVector e i) := by
  simpa only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul] using
    eval_poisson hA hJ hi he (u.smulRight v)

/-- In the Pfaffian expansion, switching the two arguments of the
second alternating form makes the two crossed terms coincide. -/
private lemma four_algebra {ι : Type*} [Fintype ι] (P S T : ι → ι → ℝ)
    (ht : ∀ k l, T l k = - T k l) :
    (4 : ℝ)⁻¹ * (∑ i, ∑ j, ∑ k, ∑ l,
      (P i j * P k l - P i k * P j l + P i l * P j k) * S i j * T k l) =
    ((2 : ℝ)⁻¹ * ∑ i, ∑ j, P i j * S i j) * ((2 : ℝ)⁻¹ * ∑ k, ∑ l, P k l * T k l) -
      (2 : ℝ)⁻¹ * ∑ i, ∑ k, P i k * ∑ j, ∑ l, P j l * (S i j * T k l) := by
  have hp :
      (∑ i, ∑ j, ∑ k, ∑ l, P i j * P k l * S i j * T k l) =
      (∑ i, ∑ j, P i j * S i j) * (∑ k, ∑ l, P k l * T k l) := by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hm :
      (∑ i, ∑ j, ∑ k, ∑ l, P i l * P j k * S i j * T k l) =
      -(∑ i, ∑ j, ∑ k, ∑ l, P i k * P j l * S i j * T k l) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ht k l, mul_neg]
  have hc :
      (∑ i, ∑ j, ∑ k, ∑ l, P i k * P j l * S i j * T k l) =
      ∑ i, ∑ k, P i k * ∑ j, ∑ l, P j l * (S i j * T k l) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hp, hm, hc]
  ring

private lemma sum_move {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ k, ∑ r, f i k r) = ∑ r, ∑ i, ∑ k, f i k r := by
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private lemma pair_trace {A : Bilinear n} (hA : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b) (hi : A.IsInvertible)
    {e : Fin n → Coord n} (he : Adapted A e) (B : Bilinear n) (hB : ∀ v, B v v = 0) :
    (2 : ℝ)⁻¹ * (∑ i : Idx n, ∑ j : Idx n, poisson A i j * B (realFrame n i) (realFrame n j)) =
    ∑ i, B (e i) (Complex.I • e i) := by
  rw [eval_poisson hA hJ hi he, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, basisVector, twist, Bool.false_eq_true, ite_false, ite_true, J_sq,
    map_neg, pair_skew hB (e i)]
  ring

private lemma pair_cross {A : Bilinear n} (hA : ∀ a, A a a = 0)
    (hJ : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b) (hi : A.IsInvertible)
    {e : Fin n → Coord n} (he : Adapted A e) (S T : Bilinear n) :
    (∑ i, ∑ k, poisson A i k * ∑ j, ∑ l, poisson A j l *
      (S (realFrame n i) (realFrame n j) * T (realFrame n k) (realFrame n l))) =
    ∑ i : Idx n, ∑ j : Idx n, S (basisVector e i) (basisVector e j) *
      T (Complex.I • basisVector e i) (Complex.I • basisVector e j) := by
  simp_rw [eval_poisson_prod hA hJ hi he, Finset.mul_sum]
  rw [sum_move]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact eval_poisson_prod hA hJ hi he
    (S.flip (basisVector e r)) (T.flip (Complex.I • basisVector e r))

/-- Mixed four-index pairing in any adapted frame. -/
theorem pairFour_frame {om : Forms n Y} (ho : Kahler om)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) (S T : Bilinear n)
    (hS : ∀ v, S v v = 0) (hT : ∀ v, T v v = 0)
    {e : Fin n → Coord n} (he : Adapted (om c x) e) :
    pairFour (om c x) S T =
      (∑ i, S (e i) (Complex.I • e i)) * (∑ i, T (e i) (Complex.I • e i)) -
      (2 : ℝ)⁻¹ * ∑ i : Idx n, ∑ j : Idx n, S (basisVector e i) (basisVector e j) *
        T (Complex.I • basisVector e i) (Complex.I • basisVector e j) := by
  have ha := (ho.1 c).2.2 x hx
  have hi := kahler_invertible ho c hx
  refine (four_algebra (poisson (om c x))
    (fun i j => S (realFrame n i) (realFrame n j))
    (fun k l => T (realFrame n k) (realFrame n l))
    (fun k l => pair_skew hT _ _)).trans ?_
  rw [pair_trace ha.1 ha.2.1 hi he S hS, pair_trace ha.1 ha.2.1 hi he T hT,
    pair_cross ha.1 ha.2.1 hi he]

private lemma jsq_sum (e : Fin n → Coord n) (T : Bilinear n) :
    (∑ i : Idx n, ∑ j : Idx n,
      (T (Complex.I • basisVector e i) (Complex.I • basisVector e j)) ^ 2) =
    ∑ i : Idx n, ∑ j : Idx n, (T (basisVector e i) (basisVector e j)) ^ 2 := by
  let p : Idx n ≃ Idx n := {
    toFun := fun i => (i.1, !i.2)
    invFun := fun i => (i.1, !i.2)
    left_inv := fun i => by simp
    right_inv := fun i => by simp }
  have h (i j : Idx n) :
      (T (Complex.I • basisVector e i) (Complex.I • basisVector e j)) ^ 2 =
      (T (basisVector e (p i)) (basisVector e (p j))) ^ 2 := by
    rcases i with ⟨i, b⟩
    rcases j with ⟨j, d⟩
    cases b <;> cases d <;> simp [p, basisVector, twist, J_sq]
  simp_rw [h]
  have h₁ (x : Coord n) : (∑ j, (T x (basisVector e (p j))) ^ 2) =
      ∑ j, (T x (basisVector e j)) ^ 2 := Equiv.sum_comp p (fun j => (T x (basisVector e j)) ^ 2)
  simp_rw [h₁]
  exact Equiv.sum_comp p (fun i => ∑ j, (T (basisVector e i) (basisVector e j)) ^ 2)

private lemma sq_diff {ι : Type*} [Fintype ι] (f g : ι → ι → ℝ)
    (h : (∑ i, ∑ j, g i j ^ 2) = ∑ i, ∑ j, f i j ^ 2) :
    (2 : ℝ)⁻¹ * (∑ i, ∑ j, f i j * g i j) =
    (2 : ℝ)⁻¹ * (∑ i, ∑ j, (f i j) ^ 2) -
      2 * ((2 : ℝ)⁻¹ * ∑ i, ∑ j, ((2 : ℝ)⁻¹ * (f i j - g i j)) ^ 2) := by
  have h₁ : (∑ i, ∑ j, ((2 : ℝ)⁻¹ * (f i j - g i j)) ^ 2) =
      (4 : ℝ)⁻¹ * ((∑ i, ∑ j, (f i j) ^ 2) - 2 * (∑ i, ∑ j, f i j * g i j) +
        (∑ i, ∑ j, (g i j) ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h₁, h]
  ring

/-- With real two-form norms, the four-index energy has opposite signs
on the primitive (1,1) and anti-invariant parts. -/
theorem pairFour_energy {om : Forms n Y} (ho : Kahler om)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) (T : Bilinear n)
    (hT : ∀ v, T v v = 0) {e : Fin n → Coord n} (he : Adapted (om c x) e) :
    pairFour (om c x) T T =
      (∑ i, T (e i) (Complex.I • e i)) ^ 2 - frameNormSq e T + 2 * frameMinusSq e T := by
  rw [pairFour_frame ho c hx T T hT hT he, sq_diff
    (fun i j => T (basisVector e i) (basisVector e j))
    (fun i j => T (Complex.I • basisVector e i) (Complex.I • basisVector e j)) (jsq_sum e T)]
  unfold frameNormSq frameMinusSq
  ring

private lemma transport_adapted {A B : Bilinear n}
    (hpos : ∀ v, v ≠ 0 → 0 < A v (Complex.I • v))
    (D : Coord n →L[ℝ] Coord n) (hJ : ∀ v, D (Complex.I • v) = Complex.I • D v)
    (hA : ∀ v w, A v w = B (D v) (D w))
    {e : Fin n → Coord n} (he : Adapted A e) : Adapted B (D ∘ e) := by
  have hi : Function.Injective D.toLinearMap := by
    intro v w hvw
    change D v = D w at hvw
    by_contra hn
    have hh := hpos (v-w) (sub_ne_zero.mpr hn)
    rw [hA, map_sub, hvw, sub_self, map_zero] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  have hs : Function.Surjective D.toLinearMap := LinearMap.injective_iff_surjective.mp hi
  refine ⟨fun i j => ?_, fun i j => ?_, fun x => ?_⟩
  · simpa only [hA, hJ, Function.comp_apply] using he.1 i j
  · simpa only [hA, Function.comp_apply] using he.2.1 i j
  · obtain ⟨v, hv⟩ := hs x
    change D v = x at hv
    obtain ⟨a,b,hv'⟩ := he.2.2 v
    refine ⟨a,b,?_⟩
    rw [← hv, hv', map_sum]
    simp only [map_add, map_smul, hJ, Function.comp_apply]

/-- Invariance under every complex-linear change of coordinates preserving
the Kähler form. Positivity already forces the change to be invertible. -/
theorem pairFour_change {om : Forms n Y} (ho : Kahler om)
    (c d : Patch n Y) {x y : Coord n} (hx : x ∈ c.dom) (hy : y ∈ d.dom)
    (D : Coord n →L[ℝ] Coord n) (hJ : ∀ v, D (Complex.I • v) = Complex.I • D v)
    (hA : ∀ v w, om c x v w = om d y (D v) (D w))
    (S T S' T' : Bilinear n) (hS : ∀ v w, S v w = S' (D v) (D w))
    (hT : ∀ v w, T v w = T' (D v) (D w))
    (hs : ∀ v, S' v v = 0) (ht : ∀ v, T' v v = 0) :
    pairFour (om c x) S T = pairFour (om d y) S' T' := by
  obtain ⟨f, _, hf⟩ := smoothAdaptedChartFrame ho c
  have he := hf x hx
  have he' := transport_adapted ((ho.1 c).2.2 x hx).2.2.1 D hJ hA he
  have hb (i : Idx n) : D (basisVector (f x) i) = basisVector (D ∘ f x) i := by
    rcases i with ⟨i,b⟩
    cases b <;> simp [basisVector, twist, hJ]
  rw [pairFour_frame ho c hx S T (fun v => (hS v v).trans (hs _))
    (fun v => (hT v v).trans (ht _)) he, pairFour_frame ho d hy S' T' hs ht he']
  simp only [hS, hT, hJ, hb, Function.comp_apply]

/-- The pointwise energy identity and the chart independence of the mixed
pairing used in the global weak primitive argument. -/
theorem pairFour_identity {om : Forms n Y} (ho : Kahler om)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
    (∀ (T : Bilinear n), (∀ v, T v v = 0) →
      ∀ e : Fin n → Coord n, Adapted (om c x) e →
      pairFour (om c x) T T =
        (∑ i, T (e i) (Complex.I • e i)) ^ 2 - frameNormSq e T + 2 * frameMinusSq e T) ∧
    (∀ (d : Patch n Y) (y : Coord n), y ∈ d.dom →
      ∀ (D : Coord n →L[ℝ] Coord n), (∀ v, D (Complex.I • v) = Complex.I • D v) →
      (∀ v w, om c x v w = om d y (D v) (D w)) →
      ∀ S T S' T' : Bilinear n, (∀ v w, S v w = S' (D v) (D w)) →
      (∀ v w, T v w = T' (D v) (D w)) →
      (∀ v, S' v v = 0) → (∀ v, T' v v = 0) →
      pairFour (om c x) S T = pairFour (om d y) S' T') := by
  exact ⟨fun T hT _ he => pairFour_energy ho c hx T hT he,
    fun d _ hy => pairFour_change ho c d hx hy⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
