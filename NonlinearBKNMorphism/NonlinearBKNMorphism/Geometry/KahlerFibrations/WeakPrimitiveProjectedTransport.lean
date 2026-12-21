import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveChartTransport

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y]

variable {c d : Patch n Y} {L K : Set (Coord n)}

def rot (n : ℕ) : Coord n →L[ℝ] Coord n :=
  Complex.I • ContinuousLinearMap.id ℝ (Coord n)

def anti (T : Bilinear n) : Bilinear n :=
  (2 : ℝ)⁻¹ • (T - (((T.comp (rot n)).flip.comp (rot n)).flip))

theorem anti_apply (T : Bilinear n) (v w : Coord n) :
    anti T v w = (2 : ℝ)⁻¹ * (T v w - T (Complex.I • v) (Complex.I • w)) := rfl

theorem skew_alt {T : Bilinear n} (h : ∀ x, T x x = 0) (v w : Coord n) :
    T w v = - T v w := by
  have he := h (v + w)
  simp only [map_add, add_apply, h, zero_add, add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem anti_alt {T : Bilinear n} (h : ∀ x, T x x = 0) (x : Coord n) :
    anti T x x = 0 := by simp [anti_apply,h]

private theorem anti_fixed {e : Coord n → Fin n → Coord n}
    {T : ℝ → Coord n → Bilinear n} (h : ∀ ε x v, T ε x v v = 0)
    (hp : ∀ r : PairIndex n, ChartDecay (fun ε x => projected (e x) (T ε x) (some r)))
    (i j : Idx n) :
    SmallError K (fun ε x => anti (T ε x) (basisVector (e x) i) (basisVector (e x) j)) := by
  have he (i j : Fin n) (b q : Bool) (hij : i < j) :
      SmallError K (fun ε x =>
        anti (T ε x) (basisVector (e x) (i,b)) (basisVector (e x) (j,q))) := by
    apply (SmallError.of_decay (hp (.inr (i,j,b,q)))).congr
    exact Eventually.of_forall fun ε x _ => by simp only [projected,slots,ite_eq_left hij,anti_apply]
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,q⟩
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact he i j b q hij
  · have ha : SmallError K
        (fun ε x => anti (T ε x) (basisVector (e x) (i,false)) (basisVector (e x) (i,true))) :=
      SmallError.of_decay (hp (.inl i))
    have hz (b : Bool) : SmallError K
        (fun ε x => anti (T ε x) (basisVector (e x) (i,b)) (basisVector (e x) (i,b))) :=
      SmallError.zero.congr (Eventually.of_forall fun ε x _ => (anti_alt (h ε x) _).symm)
    cases b <;> cases q
    · exact hz _
    · exact ha
    · exact ha.neg.congr (Eventually.of_forall fun ε x _ =>
        (skew_alt (anti_alt (h ε x)) _ _).symm)
    · exact hz _
  · exact (he j i q b hij).neg.congr (Eventually.of_forall fun ε x _ =>
      (skew_alt (anti_alt (h ε x)) _ _).symm)

private def expansion (A : Bilinear n) (e : Fin n → Coord n) (i : Idx n) (v : Coord n) :=
  if i.2 then -A v (e i.1) else A v (Complex.I • e i.1)

private theorem expansion_coeff {A : Bilinear n} {e : Fin n → Coord n}
    (hA : ∀ v, A v v = 0)
    (hJ : ∀ v w, A (Complex.I • v) (Complex.I • w) = A v w)
    (he : Adapted A e) (v : Coord n) :
    (∑ i : Idx n, expansion A e i v • basisVector e i) = v := by
  obtain ⟨a,b,hv⟩ := he.2.2 v
  have ha (j : Fin n) : A v (Complex.I • e j) = a j := by
    rw [hv, map_sum, sum_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hJ, he.1, he.2.1]
    simp
  have hb (j : Fin n) : A v (e j) = - b j := by
    rw [hv, map_sum, sum_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      skew_alt hA (e j), he.1, he.2.1]
    simp
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, expansion, basisVector, twist, ite_true, Bool.false_eq_true,
    ite_false, ha, hb, neg_neg]
  exact (Finset.sum_congr rfl (fun _ _ => add_comm _ _)).trans hv.symm

omit [T2Space Y] in
private theorem expansion_cont {om : Forms n Y} (ho : Kahler om) (hKd : K ⊆ d.dom)
    {e : Coord n → Fin n → Coord n}
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z => e z i) d.dom)
    {V : Coord n → Coord n} (hv : ContinuousOn V K) (i : Idx n) :
    ContinuousOn (fun z => expansion (om d z) (e z) i (V z)) K := by
  have h := ((ho.1 d).1.continuousOn.mono hKd).clm_apply hv
  have h' := (he i.1).continuousOn.mono hKd
  unfold expansion
  by_cases hi : i.2 = true
  · simp only [hi,ite_true]
    exact (h.clm_apply h').neg
  · simp only [ite_eq_right hi]
    exact h.clm_apply (h'.const_smul Complex.I)

omit [T2Space Y] in
theorem small_anti {om : Forms n Y} (ho : Kahler om) (hk : IsCompact K) (hKd : K ⊆ d.dom)
    {e : Coord n → Fin n → Coord n}
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z => e z i) d.dom)
    (hA : ∀ x ∈ d.dom, Adapted (om d x) (e x))
    {T : ℝ → Coord n → Bilinear n} (h : ∀ ε x v, T ε x v v = 0)
    (hp : ∀ r : PairIndex n, ChartDecay (fun ε x => projected (e x) (T ε x) (some r)))
    {V W : Coord n → Coord n} (hv : ContinuousOn V K) (hw : ContinuousOn W K) :
    SmallError K (fun ε x => anti (T ε x) (V x) (W x)) := by
  have h₁ (i j : Idx n) :=
    (anti_fixed h hp i j).mul hk ((expansion_cont ho hKd he hv i).mul
      (expansion_cont ho hKd he hw j))
  apply (SmallError.sum (fun i => SmallError.sum (h₁ i))).congr
  refine Eventually.of_forall fun ε x hx => ?_
  have hx' := (ho.1 d).2.2 x (hKd hx)
  have h₂ := expansion_coeff hx'.1 hx'.2.1 (hA x (hKd hx))
  have h₃ : anti (T ε x) (V x) (W x) =
      anti (T ε x) (∑ i, expansion (om d x) (e x) i (V x) • basisVector (e x) i)
        (∑ i, expansion (om d x) (e x) i (W x) • basisVector (e x) i) := by
    rw [h₂, h₂]
  rw [h₃, map_sum (anti (T ε x)), sum_apply]
  simp only [map_sum, map_smul, smul_apply, smul_eq_mul, mul_assoc, Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem onOverlapAnti_decay {om : Forms n Y} (ho : Kahler om)
    (hc : SmoothPatch c) (hd : SmoothPatch d)
    (hL : IsCompact L) (hLc : L ⊆ c.dom) (hK : IsCompact K) (hKd : K ⊆ d.dom)
    {e : Coord n → Fin n → Coord n}
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z => e z i) d.dom)
    (hA : ∀ x ∈ d.dom, Adapted (om d x) (e x))
    {T : ℝ → Coord n → Bilinear n} (h : ∀ ε x v, T ε x v v = 0)
    (hp : ∀ r : PairIndex n, ChartDecay (fun ε x => projected (e x) (T ε x) (some r)))
    (hs : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ y ∉ K, T ε y = 0) (v w : Coord n) :
    SmallError L (fun ε x => onOverlap₂ c d (fun y => anti (T ε y)) x v w) := by
  apply small_on_target hc hd hL hLc hK hKd
  · have hsub : compactOverlap c d L K ⊆ d.dom :=
      fun _ hy => hKd hy.1
    apply (small_anti ho (compactOverlap_compact hL hLc hK hKd) hsub he hA h hp
      (movedDirection_cont hc hd hLc hKd v) (movedDirection_cont hc hd hLc hKd w)).congr
    refine Eventually.of_forall fun ε y hy => ?_
    obtain ⟨_,_,_,hi,he'⟩ := compactOverlap_data hLc hKd hy
    simp only [onOverlap₂,ite_eq_left hi,he',movedDirection]
  · filter_upwards [hs] with ε hε x _ hx
    unfold onOverlap₂
    split
    next h => simp [hε _ (hx h),anti_apply]
    next => rfl

omit [T2Space Y] in
theorem change_complex (hc : SmoothPatch c) (hd : SmoothPatch d) {x : Coord n}
    (hx : x ∈ c.dom) (hi : c.param x ∈ chartSet d) (v : Coord n) :
    fderiv ℝ (changeParam c d) x (Complex.I • v) =
      Complex.I • fderiv ℝ (changeParam c d) x v := by
  have hh := ((overlap_transition hc hd hx hi).differentiableAt
    (by simp)).hasFDerivAt.restrictScalars ℝ
  rw [hh.fderiv]
  exact map_smul (fderiv ℂ (changeParam c d) x) Complex.I v

omit [T2Space Y] in
theorem anti_change (hc : SmoothPatch c) (hd : SmoothPatch d)
    (T : Coord n → Bilinear n) {x : Coord n} (hx : x ∈ c.dom) (v w : Coord n) :
    onOverlap₂ c d (fun y => anti (T y)) x v w =
      (2 : ℝ)⁻¹ * (onOverlap₂ c d T x v w -
        onOverlap₂ c d T x (Complex.I • v) (Complex.I • w)) := by
  unfold onOverlap₂
  split
  next hi => rw [anti_apply,change_complex hc hd hx hi,change_complex hc hd hx hi]
  next => simp

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

omit [T2Space Y] in
private theorem moved_adapted {om : Forms n Y} (ho : Kahler om)
    (hc : SmoothPatch c) (hd : SmoothPatch d) {x : Coord n}
    (hx : x ∈ c.dom) (hi : c.param x ∈ chartSet d) {e : Fin n → Coord n}
    (he : Adapted (om c x) e) :
    Adapted (om d (changeParam c d x)) (fun i => fderiv ℝ (changeParam c d) x (e i)) := by
  obtain ⟨hy,hg,ht⟩ := transition_data c d hx hi
  let D := fderiv ℝ (changeParam c d) x
  have hD : ∀ a b, om c x a b = om d (changeParam c d x) (D a) (D b) :=
    ho.2 c d x _ hx hy hg ht
  have hJ (v) : D (Complex.I • v) = Complex.I • D v := change_complex hc hd hx hi v
  have hinj : Function.Injective D.toLinearMap := by
    intro v w hv
    by_contra hn
    have hh := ((ho.1 c).2.2 x hx).2.2.1 (v-w) (sub_ne_zero.mpr hn)
    change D v = D w at hv
    rw [hD, map_sub, hv, sub_self, map_zero, zero_apply] at hh
    exact (lt_irrefl _ hh)
  have hs : Function.Surjective D.toLinearMap := LinearMap.injective_iff_surjective.mp hinj
  change Adapted _ (fun i => D (e i))
  refine ⟨fun i j => ?_,fun i j => ?_,fun v => ?_⟩
  · rw [← hJ,← hD,he.1]
  · rw [← hD,he.2.1]
  · obtain ⟨w,hw⟩ := hs v
    obtain ⟨a,b,hb⟩ := he.2.2 w
    refine ⟨a,b,?_⟩
    change D w = v at hw
    rw [← hw,hb,map_sum]
    simp only [map_add,map_smul,hJ]

omit [T2Space Y] in
theorem trace_change {om : Forms n Y} (ho : Kahler om)
    (hc : SmoothPatch c) (hd : SmoothPatch d) {x : Coord n}
    (hx : x ∈ c.dom) (hi : c.param x ∈ chartSet d)
    {u e : Fin n → Coord n} (hu : Adapted (om c x) u)
    (he : Adapted (om d (changeParam c d x)) e)
    (T : Coord n → Bilinear n) (ha : ∀ z v, T z v v = 0) :
    (∑ i, onOverlap₂ c d T x (u i) (Complex.I • u i)) =
      projected e (T (changeParam c d x)) none := by
  have hy : changeParam c d x ∈ d.dom := (readSpec d hi).1
  have H {t : Fin n → Coord n} (ht : Adapted (om d (changeParam c d x)) t) :=
    contraction_formula ho d hy (T (changeParam c d x)) (ha _) ht
  have ht := (H (moved_adapted ho hc hd hx hi hu)).symm.trans (H he)
  simp only [onOverlap₂,ite_eq_left hi,change_complex hc hd hx hi]
  exact ht

theorem onOverlapTrace_decay {om : Forms n Y} (ho : Kahler om)
    (hc : SmoothPatch c) (hd : SmoothPatch d)
    (hL : IsCompact L) (hLc : L ⊆ c.dom) (hK : IsCompact K) (hKd : K ⊆ d.dom)
    {u e : Coord n → Fin n → Coord n}
    (hu : ∀ x ∈ c.dom, Adapted (om c x) (u x))
    (hA : ∀ x ∈ d.dom, Adapted (om d x) (e x))
    {T : ℝ → Coord n → Bilinear n} (h : ∀ ε x v, T ε x v v = 0)
    (hp : ChartDecay (fun ε x => projected (e x) (T ε x) none))
    (hs : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ y ∉ K, T ε y = 0) :
    SmallError L (fun ε x =>
      ∑ i, onOverlap₂ c d (T ε) x (u x i) (Complex.I • u x i)) := by
  apply small_on_target hc hd hL hLc hK hKd
  · apply (SmallError.of_decay hp).congr
    refine Eventually.of_forall fun ε y hy => ?_
    obtain ⟨_,hl,_,hi,he'⟩ := compactOverlap_data hLc hKd hy
    have he : Adapted (om d (changeParam c d (changeParam d c y))) (e y) := by
      rw [he']
      exact hA y (hKd hy.1)
    have ht := trace_change ho hc hd (hLc hl) hi (hu _ (hLc hl)) he (T ε) (h ε)
    rw [he'] at ht
    exact ht.symm
  · filter_upwards [hs] with ε hε x _ hx
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold onOverlap₂
    split
    next hi => simp [hε _ (hx hi)]
    next => rfl

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
