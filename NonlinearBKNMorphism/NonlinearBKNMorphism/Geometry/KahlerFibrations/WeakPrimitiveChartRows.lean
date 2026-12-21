import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveGraphCriterion
import NonlinearBKNMorphism.Geometry.KahlerFibrations.DistributionalKahlerTrace
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothAdaptedKahlerFrame

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

namespace Distributional
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

/-- Unpacked chartwise invariance under the complex structure. -/
def TypeOneOne (u : OneForm n Y) :=
  ∀ (c : Patch n Y) (φ : Coord n → ℝ), Test c φ →
    ∀ v w, ext (u c) (Complex.I • v) (Complex.I • w) φ = ext (u c) v w φ

def signed (f : Coord n → ℝ) (b : Bool) : Coord n → ℝ :=
  if b then -f else f

private theorem weak_signed (f : Coord n → ℝ) (v w : Coord n) (φ : Coord n → ℝ)
    (a : Coord n → Coord n →L[ℝ] ℝ) :
    (∑ b : Bool, weakTerm (fun z => a z (if b then v else w)) (signed f b)
      (if b then w else v) φ) = ext a v w (φ * f) := by
  rw [Fintype.sum_bool]
  have he : f * φ = φ * f := mul_comm _ _
  have hm : -f * φ = -(φ * f) := by rw [neg_mul, he]
  simp only [signed, weakTerm, Bool.false_eq_true, ite_false, ite_true, he, hm, fderiv_neg,
    neg_apply, neg_neg, ext, neg_mul, integral_neg]
  ring

/-- The trace row is now expressed entirely by the coordinate coefficient
functions occurring in the Friedrichs lemma. No derivative of an adapted
frame occurs in an individual term. -/
theorem Primitive.weak_trace_row {om : Forms n Y} {u : OneForm n Y}
    (h : Primitive om u) (ho : Kahler om) (c : Patch n Y)
    (φ : Coord n → ℝ) (hφ : Test c φ) :
    (∑ q : (Idx n × Idx n) × Bool,
      weakTerm (fun z => u c z (if q.2 then realFrame n q.1.2 else realFrame n q.1.1))
        (signed (fun z => contractionCoeff (om c z) q.1) q.2)
        (if q.2 then realFrame n q.1.1 else realFrame n q.1.2) φ) = 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [weak_signed]
  exact h.contraction ho c φ hφ

def twist (b : Bool) (v : Coord n) : Coord n :=
  if b then Complex.I • v else v

theorem TypeOneOne.weak_anti_row {u : OneForm n Y}
    (h : TypeOneOne u) (c : Patch n Y) (φ : Coord n → ℝ) (hφ : Test c φ)
    (v w : Coord n) :
    (∑ q : Bool × Bool,
      weakTerm (fun z => u c z (if q.2 then twist q.1 v else twist q.1 w))
        (signed (fun _ => if q.1 then (-1 : ℝ) else 1) q.2)
        (if q.2 then twist q.1 w else twist q.1 v) φ) = 0 := by
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [weak_signed (fun _ => (-1 : ℝ)) (twist true v) (twist true w) φ (u c),
      weak_signed (fun _ => (1 : ℝ)) (twist false v) (twist false w) φ (u c)]
  have hp : φ * (fun _ => (1 : ℝ)) = φ := by ext x; simp
  have hm : φ * (fun _ => (-1 : ℝ)) = -φ := by ext x; simp
  have he (x y : Coord n) : ext (u c) x y (-φ) = -ext (u c) x y φ := by
    simp only [ext, fderiv_neg, neg_apply, neg_neg, neg_mul, integral_neg]
    ring
  simp only [twist, Bool.false_eq_true, ite_false, ite_true, hp, hm, he, h c φ hφ, neg_add_cancel]

end Distributional

namespace Distributional
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

abbrev Directions (n : ℕ) := Idx n × Bool
abbrev Terms (n : ℕ) := (Idx n × Idx n) × Bool × Bool

def axis (q : Directions n) : Coord n := twist q.2 (realFrame n q.1)

def direction (k : Terms n) : Coord n :=
  axis (if k.2.2 then k.1.1 else k.1.2, k.2.1)

def component (k : Terms n) : Directions n :=
  (if k.2.2 then k.1.2 else k.1.1, k.2.1)

def rowWeight (A : Coord n → Bilinear n)
    (g : PairIndex n → Idx n × Idx n → Coord n → ℝ)
    (r : Option (PairIndex n)) (ij : Idx n × Idx n) (b : Bool) : Coord n → ℝ :=
  match r with
    | none => if b then 0 else fun z => contractionCoeff (A z) ij
    | some j => signed (g j ij) b

/-- A trace row or a linear combination of anti-invariant coordinate
components. The two Boolean indices implement J-pullback and antisymmetry. -/
def rowCoeff (A : Coord n → Bilinear n)
    (g : PairIndex n → Idx n × Idx n → Coord n → ℝ)
    (r : Option (PairIndex n)) (k : Terms n) : Coord n → ℝ :=
  signed (rowWeight A g r k.1 k.2.1) k.2.2

private theorem chart_test_mul {c : Patch n Y} {O : Set (Coord n)} (ho : IsOpen O)
    (hi : O ⊆ c.dom) {φ g : Coord n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O)
    (hg : ContDiffOn ℝ ∞ g O) : Test c (φ * g) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hc.mul_right, tsupport_mul_subset_left.trans (hs.trans hi)⟩
  intro z
  by_cases hz : z ∈ O
  · exact hφ.contDiffAt.mul (hg.contDiffAt (ho.mem_nhds hz))
  · have ht : z ∉ tsupport φ := fun h => hz (hs h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds ht] with t h
    simp [image_eq_zero_of_notMem_tsupport h]

private theorem ext_neg (u : Coord n → Coord n →L[ℝ] ℝ) (v w : Coord n)
    (φ : Coord n → ℝ) :
    ext u v w (-φ) = -ext u v w φ := by
  simp only [ext, fderiv_neg, neg_apply, neg_neg, neg_mul, integral_neg]
  ring

/-- All coefficient rows annihilate a weakly primitive type-(1,1) derivative
on every subchart. This accounts for moving frames, as the weights of the
anti-invariant part can be arbitrary smooth functions on the subchart. -/
theorem test_rows {u : OneForm n Y} {om : Forms n Y} (ho : Kahler om)
    (ht : Primitive om u) (ha : TypeOneOne u) (c : Patch n Y)
    {O : Set (Coord n)} (hO : IsOpen O) (hi : O ⊆ c.dom)
    (g : PairIndex n → Idx n × Idx n → Coord n → ℝ)
    (hg : ∀ j ij, ContDiffOn ℝ ∞ (g j ij) O)
    (r : Option (PairIndex n)) (φ : Coord n → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
    (∑ k : Terms n, weakTerm (fun z => u c z (axis (component k)))
      (rowCoeff (om c) g r k) (direction k) φ) = 0 := by
  have hterm (ij : Idx n × Idx n) (b : Bool) :
      (∑ t : Bool, weakTerm (fun z => u c z (axis (component (ij,b,t))))
        (rowCoeff (om c) g r (ij,b,t)) (direction (ij,b,t)) φ) =
      ext (u c) (axis (ij.2,b)) (axis (ij.1,b))
        (φ * rowWeight (om c) g r ij b) := by
    let f := rowWeight (om c) g r ij b
    refine Eq.trans ?_ (weak_signed f (axis (ij.2,b)) (axis (ij.1,b)) φ (u c))
    refine Finset.sum_congr rfl fun t _ => ?_
    cases r <;> cases t <;> rfl
  rw [Fintype.sum_prod_type]
  have hprod (ij : Idx n × Idx n) :
      (∑ bt : Bool × Bool, weakTerm (fun z => u c z (axis (component (ij,bt))))
        (rowCoeff (om c) g r (ij,bt)) (direction (ij,bt)) φ) =
      ∑ b : Bool, ext (u c) (axis (ij.2,b)) (axis (ij.1,b))
        (φ * rowWeight (om c) g r ij b) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => hterm ij b
  simp_rw [hprod]
  cases r with
  | none =>
    have he (v w : Coord n) : ext (u c) v w 0 = 0 := by simp [ext]
    simp only [rowWeight, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_zero,
      he, zero_add]
    exact ht.contraction ho c φ ⟨hφ,hc,hs.trans hi⟩
  | some j =>
    refine Finset.sum_eq_zero fun ij _ => ?_
    have hx := ha c _ (chart_test_mul hO hi hφ hc hs (hg j ij))
      (realFrame n ij.2) (realFrame n ij.1)
    simp only [rowWeight, Fintype.sum_bool, axis, twist, signed, ite_true, Bool.false_eq_true, ite_false,
      mul_neg, ext_neg, hx, neg_add_cancel]
end Distributional

namespace Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {P : Type*} [Fintype P]
  {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type*}
  {inc : S → H} {D : S → E}
  {L : Localizations n P (Directions n) (Option (PairIndex n)) (Terms n) S H E inc D}
  {a : H}

/-- Identification of the finite coordinate rows with the Kähler trace
and moving-frame linear combinations of anti-invariant components.
Only values inside each chart are used. -/
structure RowRealization (U : ChartRepresentative L a) (om : Forms n Y)
    (u : OneForm n Y) where
  chart : P → Patch n Y
  inside : ∀ p, L.dom p ⊆ (chart p).dom
  weight : P → PairIndex n → Idx n × Idx n → Coord n → ℝ
  smooth : ∀ p j ij, ContDiffOn ℝ ∞ (weight p j ij) (L.dom p)
  coeff : ∀ p r k x, x ∈ L.dom p →
    L.B p r k x = rowCoeff (om (chart p)) (weight p) r k x
  dir : ∀ p r k, L.v p r k = direction k
  arg : ∀ p r k, L.pick p r k = component k
  raw : ∀ p i, ∀ᵐ x ∂chartLebesgue n, x ∈ L.dom p →
    U.raw p i x = u (chart p) x (axis i)

theorem RowRealization.testZero {U : ChartRepresentative L a} {om : Forms n Y}
    {u : OneForm n Y} (R : RowRealization U om u)
    (ho : Kahler om) (ht : Primitive om u) (ha : TypeOneOne u) : U.TestZero := by
  intro p r ψ hψ hc hs
  refine Eq.trans ?_ (test_rows ho ht ha (R.chart p) (L.open_dom p) (R.inside p)
    (R.weight p) (R.smooth p) r ψ hψ hc hs)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [R.arg, R.dir]
  have he : L.B p r k * ψ = rowCoeff (om (R.chart p)) (R.weight p) r k * ψ := by
    funext x
    by_cases hx : x ∈ L.dom p
    · simp only [Pi.mul_apply, R.coeff p r k x hx]
    · have hz : x ∉ tsupport ψ := fun h => hx (hs h)
      simp [image_eq_zero_of_notMem_tsupport hz]
  unfold weakTerm
  rw [← he]
  apply integral_congr_ae
  filter_upwards [R.raw p (component k)] with x hx
  by_cases hz : x ∈ L.dom p
  · rw [hx hz]
  · have hn : x ∉ tsupport (fderiv ℝ (L.B p r k * ψ)) :=
      fun h => hz (hs (tsupport_mul_subset_right (tsupport_fderiv_subset ℝ h)))
    simp [image_eq_zero_of_notMem_tsupport hn]

end Distributional

namespace Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

def slots : PairIndex n → Option (Idx n × Idx n)
  | .inl i => some ((i,false),(i,true))
  | .inr (i,j,b,c) => if i < j then some ((i,b),(j,c)) else none

def basisVector (e : Fin n → Coord n) (i : Idx n) := twist i.2 (e i.1)

def pairWeight (e : Fin n → Coord n) (r : PairIndex n) (ij : Idx n × Idx n) : ℝ :=
  match slots r with
  | none => 0
  | some xy => (2 : ℝ)⁻¹ * (delta ij.2 (basisVector e xy.1) * delta ij.1 (basisVector e xy.2))

def projected (e : Fin n → Coord n) (T : Bilinear n) :
    Option (PairIndex n) → ℝ
  | none => ∑ i, T (e i) (Complex.I • e i)
  | some r =>
    match slots r with
    | none => 0
    | some xy =>
      let v := basisVector e xy.1
      let w := basisVector e xy.2
      (2 : ℝ)⁻¹ * (T v w - T (Complex.I • v) (Complex.I • w))

theorem pairWeight_smooth {c : Patch n Y} {e : Coord n → Fin n → Coord n}
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z => e z i) c.dom)
    (r : PairIndex n) (ij : Idx n × Idx n) :
    ContDiffOn ℝ ∞ (fun z => pairWeight (e z) r ij) c.dom := by
  have hb (i : Idx n) : ContDiffOn ℝ ∞ (fun z => basisVector (e z) i) c.dom := by
    unfold basisVector twist
    by_cases hi : i.2 = true
    · simp only [hi, ite_true]
      exact (he _).const_smul _
    · simp only [ite_eq_right hi]
      exact he _
  unfold pairWeight
  cases slots r with
  | none => exact contDiffOn_const
  | some xy =>
    exact contDiffOn_const.mul (((delta ij.2).contDiff.comp_contDiffOn (hb xy.1)).mul
      ((delta ij.1).contDiff.comp_contDiffOn (hb xy.2)))

private theorem doubleExpand (T : Bilinear n) (v w : Coord n) (b : Bool) :
    (∑ ij : Idx n × Idx n, (delta ij.2 v * delta ij.1 w) *
      T (twist b (realFrame n ij.2)) (twist b (realFrame n ij.1))) =
      T (twist b v) (twist b w) := by
  have hx (y : Coord n) : (∑ i, delta i y • twist b (realFrame n i)) = twist b y := by
    have ha : ∑ i, delta i y • realFrame n i = y := (realFrame n).sum_repr y
    cases b with
    | false => exact ha
    | true =>
      have ht := congrArg (fun x : Coord n => Complex.I • x) ha
      simpa only [Finset.smul_sum, smul_comm Complex.I, twist, ite_true] using ht
  rw [Fintype.sum_prod_type, ← hx v, ← hx w, map_sum T, sum_apply]
  simp only [map_sum, map_smul, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem expand_anti (T : Bilinear n) (e : Fin n → Coord n) (r : PairIndex n) :
    (∑ ij : Idx n × Idx n, pairWeight e r ij *
      (T (realFrame n ij.2) (realFrame n ij.1) -
        T (Complex.I • realFrame n ij.2) (Complex.I • realFrame n ij.1))) =
      projected e T (some r) := by
  simp only [projected, pairWeight]
  cases slots r with
  | none => simp
  | some xy =>
    let v := basisVector e xy.1
    let w := basisVector e xy.2
    have h₁ : (∑ ij : Idx n × Idx n, (delta ij.2 v * delta ij.1 w) *
        T (realFrame n ij.2) (realFrame n ij.1)) = T v w := doubleExpand T v w false
    have h₂ : (∑ ij : Idx n × Idx n, (delta ij.2 v * delta ij.1 w) *
        T (Complex.I • realFrame n ij.2) (Complex.I • realFrame n ij.1)) =
        T (Complex.I • v) (Complex.I • w) := doubleExpand T v w true
    simp_rw [mul_assoc (2 : ℝ)⁻¹, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁, h₂]

/-- The chart rows act on a first jet M by taking the alternating part
T(v,w)=M(v,w)−M(w,v), then its trace and anti-invariant coordinates. -/
theorem projected_row {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) (e : Coord n → Fin n → Coord n)
    (he : Adapted (om c z) (e z)) (M T : Bilinear n)
    (hT : ∀ v w, T v w = M v w - M w v) (r : Option (PairIndex n)) :
    (∑ k : Terms n, rowCoeff (om c) (fun j ij x => pairWeight (e x) j ij) r k z *
      M (direction k) (axis (component k))) = projected (e z) T r := by
  have hterm (ij : Idx n × Idx n) (b : Bool) :
      (∑ t : Bool, rowCoeff (om c) (fun j ij x => pairWeight (e x) j ij) r (ij,b,t) z *
        M (direction (ij,b,t)) (axis (component (ij,b,t)))) =
      rowWeight (om c) (fun j ij x => pairWeight (e x) j ij) r ij b z *
        T (axis (ij.2,b)) (axis (ij.1,b)) := by
    rw [Fintype.sum_bool, hT]
    simp only [direction, component, rowCoeff, signed, Pi.neg_apply, Bool.false_eq_true,
      ite_true, ite_false]
    ring
  rw [Fintype.sum_prod_type]
  have hprod (ij : Idx n × Idx n) :
      (∑ bt : Bool × Bool, rowCoeff (om c) (fun j ij x => pairWeight (e x) j ij) r (ij,bt) z *
          M (direction (ij,bt)) (axis (component (ij,bt)))) =
      ∑ b : Bool, rowWeight (om c) (fun j ij x => pairWeight (e x) j ij) r ij b z *
          T (axis (ij.2,b)) (axis (ij.1,b)) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => hterm ij b
  simp_rw [hprod]
  cases r with
  | none =>
    have hα : ∀ a, T a a = 0 := fun a => by rw [hT, sub_self]
    simp only [Fintype.sum_bool, rowWeight, ite_true, Bool.false_eq_true, ite_false,
      Pi.zero_apply, zero_mul, zero_add]
    exact contraction_formula ho c hz T hα he
  | some j =>
    refine Eq.trans ?_ (expand_anti T (e z) j)
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [Fintype.sum_bool, rowWeight, signed, axis, twist, ite_true, Bool.false_eq_true,
      ite_false, Pi.neg_apply]
    ring
end Distributional

namespace Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

def frameRow (om : Forms n Y) (c : Patch n Y) (e : Coord n → Fin n → Coord n) :=
  rowCoeff (om c) (fun j ij x => pairWeight (e x) j ij)

private theorem signed_smooth {O : Set (Coord n)} {f : Coord n → ℝ}
    (h : ContDiffOn ℝ ∞ f O) (b : Bool) : ContDiffOn ℝ ∞ (signed f b) O := by
  cases b
  · exact h
  · exact h.neg

theorem frameRow_smooth {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {e : Coord n → Fin n → Coord n} (he : ∀ i, ContDiffOn ℝ ∞ (fun z => e z i) c.dom)
    (r : Option (PairIndex n)) (k : Terms n) : ContDiffOn ℝ ∞ (frameRow om c e r k) c.dom := by
  apply signed_smooth
  cases r with
  | none =>
    simp only [rowWeight]
    split
    · exact contDiffOn_const (c := (0 : ℝ))
    · exact fun z hz => (contractionCoeff_smooth ho c k.1 hz).contDiffWithinAt
  | some j => exact signed_smooth (pairWeight_smooth he j k.1) _

/-- Realization of the local operator in the Friedrichs construction, from
the Kähler chart and the original distributional hypotheses alone. -/
theorem chartRows {om : Forms n Y} (ho : Kahler om) (c : Patch n Y) :
    ∃ e : Coord n → Fin n → Coord n,
      (∀ i, ContDiffOn ℝ ∞ (fun z => e z i) c.dom) ∧
      (∀ z ∈ c.dom, Adapted (om c z) (e z)) ∧
      (∀ r k, ContDiffOn ℝ ∞ (frameRow om c e r k) c.dom) ∧
      (∀ z ∈ c.dom, ∀ M T : Bilinear n, (∀ v w, T v w = M v w - M w v) → ∀ r,
        (∑ k : Terms n, frameRow om c e r k z * M (direction k) (axis (component k))) =
          projected (e z) T r) ∧
      (∀ u : OneForm n Y, Primitive om u → TypeOneOne u → ∀ r φ, Test c φ →
        (∑ k : Terms n, weakTerm (fun z => u c z (axis (component k)))
          (frameRow om c e r k) (direction k) φ) = 0) := by
  obtain ⟨e,he,ha⟩ := smoothAdaptedChartFrame ho c
  exact ⟨e,he,ha,frameRow_smooth ho c he,
    fun z hz M T hT r => projected_row ho c hz e (ha z hz) M T hT r,
    fun _ ht hu r φ hφ => test_rows ho ht hu c c.openDom (Set.Subset.refl _)
      _ (pairWeight_smooth he) r φ hφ.1 hφ.2.1 hφ.2.2⟩

end Distributional

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
end
