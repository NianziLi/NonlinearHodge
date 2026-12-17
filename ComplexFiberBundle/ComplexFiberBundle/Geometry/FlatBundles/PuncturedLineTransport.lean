import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy

set_option maxHeartbeats 2700000

/- Three punctures at 1, 2 and 3.
The two open sets below cover the thrice-punctured complex line. Locally
constant transition labels on their overlap give transport on actual
paths and a homomorphism on the fundamental group at zero. -/

abbrev PuncturedLine := {z : ℂ // z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 3}

def basepoint : PuncturedLine := ⟨0, by norm_num⟩

theorem isOpen_puncturedLine : IsOpen {z : ℂ | z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 3} :=
  (isOpen_ne_fun continuous_id continuous_const).inter
    ((isOpen_ne_fun continuous_id continuous_const).inter (isOpen_ne_fun continuous_id continuous_const))

abbrev Loops := FundamentalGroup PuncturedLine basepoint

def Generates (s : Fin 3 → Loops) : Prop :=
  ∀ K : Subgroup Loops, (∀ i, s i ∈ K) → ∀ g : Loops, g ∈ K

namespace Cuts

open Filter unitInterval
open scoped Topology Classical

abbrev S := PuncturedLine

def gap (x : ℝ) : ℝ := min |x - 1| (min |x - 2| |x - 3|)
def orient (i : Bool) (y : ℝ) : ℝ := if i then -y else y
def height (i : Bool) (z : ℂ) : ℝ := gap z.re + orient i z.im
def side (i : Bool) (x : S) : Prop := 0 < height i x.val
def Both (x : S) : Prop := side false x ∧ side true x

def middle : S := ⟨⟨3 / 2, 0⟩, by
  refine ⟨?_, ?_, ?_⟩ <;> intro e
  all_goals
    have h := congrArg Complex.re e
    norm_num at h⟩

def rightMiddle : S := ⟨⟨5 / 2, 0⟩, by
  refine ⟨?_, ?_, ?_⟩ <;> intro e
  all_goals
    have h := congrArg Complex.re e
    norm_num at h⟩

def outside : S := ⟨4, by norm_num⟩

theorem base_side (i : Bool) : side i basepoint := by
  cases i <;> norm_num [side, height, gap, orient, basepoint, min_def]

theorem base_both : Both basepoint := ⟨base_side false, base_side true⟩

theorem middle_both : Both middle := by
  constructor <;> norm_num [side, height, gap, orient, middle, min_def]

theorem rightMiddle_both : Both rightMiddle := by
  constructor <;> norm_num [side, height, gap, orient, rightMiddle, min_def]

theorem outside_both : Both outside := by
  constructor <;> norm_num [side, height, gap, orient, outside, min_def]

theorem gap_cont : Continuous gap := by
  unfold gap
  exact (continuous_id.sub continuous_const).abs.min
    ((continuous_id.sub continuous_const).abs.min (continuous_id.sub continuous_const).abs)

theorem orient_cont (i : Bool) : Continuous (orient i) := by
  cases i
  · exact continuous_id
  · exact continuous_id.neg

theorem height_cont (i : Bool) : Continuous (height i) :=
  (gap_cont.comp Complex.continuous_re).add
    ((orient_cont i).comp Complex.continuous_im)

theorem side_open (i : Bool) : IsOpen {x : S | side i x} :=
  isOpen_lt continuous_const ((height_cont i).comp continuous_subtype_val)

theorem safe_point (i : Bool) (z : ℂ) (h : 0 < height i z) :
    z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst z <;> cases i <;>
    norm_num [height, gap, orient, min_def] at h

theorem gap_nonneg (x : ℝ) : 0 ≤ gap x :=
  le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))

theorem real_gap (x : S) (h : x.val.im = 0) : 0 < gap x.val.re := by
  refine lt_min ?_ (lt_min ?_ ?_)
  · apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro e
    apply x.property.1
    exact Complex.ext (by simpa using e) (by simpa using h)
  · apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro e
    apply x.property.2.1
    exact Complex.ext (by simpa using e) (by simpa using h)
  · apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro e
    apply x.property.2.2
    exact Complex.ext (by simpa using e) (by simpa using h)

theorem cover (x : S) : ∃ i, side i x := by
  rcases lt_trichotomy x.val.im 0 with h | h | h
  · refine ⟨true, ?_⟩
    change 0 < gap x.val.re + -x.val.im
    exact add_pos_of_nonneg_of_pos (gap_nonneg _) (neg_pos.mpr h)
  · refine ⟨false, ?_⟩
    change 0 < gap x.val.re + x.val.im
    rw [h, add_zero]
    exact real_gap x h
  · refine ⟨false, ?_⟩
    change 0 < gap x.val.re + x.val.im
    exact add_pos_of_nonneg_of_pos (gap_nonneg _) h

theorem overlap_gap {x : S} (h : Both x) : 0 < gap x.val.re := by
  have hp := h.1
  have hn := h.2
  change 0 < gap x.val.re + x.val.im at hp
  change 0 < gap x.val.re + -x.val.im at hn
  linarith

theorem both_of_distinct {i j : Bool} {x : S}
    (hi : side i x) (hj : side j x) (hne : i ≠ j) : Both x := by
  cases i <;> cases j
  · exact (hne rfl).elim
  · exact ⟨hi, hj⟩
  · exact ⟨hj, hi⟩
  · exact (hne rfl).elim

def mix (t : I) (x y : ℝ) : ℝ := (1 - (t : ℝ)) * x + (t : ℝ) * y

theorem mix_zero (x y : ℝ) : mix 0 x y = x := by simp [mix]
theorem mix_one (x y : ℝ) : mix 1 x y = y := by simp [mix]
theorem mix_self (t : I) (x : ℝ) : mix t x x = x := by
  unfold mix
  ring

theorem mix_pos (t : I) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < mix t x y := by
  rcases lt_or_eq_of_le t.property.1 with ht | ht
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) hx.le) (mul_pos ht hy)
  · simpa [mix, ← ht] using hx

theorem mix_cont {Y : Type*} [TopologicalSpace Y]
    {t : Y → I} {x y : Y → ℝ} (ht : Continuous t) (hx : Continuous x)
    (hy : Continuous y) : Continuous (fun z => mix (t z) (x z) (y z)) := by
  have ht' : Continuous (fun z : Y => (t z : ℝ)) := continuous_subtype_val.comp ht
  have h1 : Continuous (fun _ : Y => (1 : ℝ)) := continuous_const
  exact ((h1.sub ht').mul hx).add (ht'.mul hy)

def mid (t s r : I) : I :=
  ⟨mix t s r, by
    constructor
    · exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr t.property.2) s.property.1)
        (mul_nonneg t.property.1 r.property.1)
    · have h := add_le_add
        (mul_le_mul_of_nonneg_left s.property.2 (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left r.property.2 t.property.1)
      simpa [mix] using h⟩

theorem mid_zero (s r : I) : mid 0 s r = s := Subtype.ext (mix_zero _ _)
theorem mid_one (s r : I) : mid 1 s r = r := Subtype.ext (mix_one _ _)
theorem mid_self (t s : I) : mid t s s = s := Subtype.ext (mix_self _ _)
theorem mid_unit (t : I) : mid t 0 1 = t := by
  apply Subtype.ext
  change mix t 0 1 = (t : ℝ)
  simp [mix]

theorem mid_between (t : I) {s r : I} (h : s ≤ r) : s ≤ mid t s r ∧ mid t s r ≤ r := by
  have h' : (s : ℝ) ≤ r := h
  change (s : ℝ) ≤ mix t s r ∧ mix t s r ≤ r
  constructor
  · calc
      (s : ℝ) = mix t s s := (mix_self _ _).symm
      _ ≤ mix t s r := add_le_add le_rfl (mul_le_mul_of_nonneg_left h' t.property.1)
  · calc
      mix t s r ≤ mix t r r := add_le_add
        (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr t.property.2)) le_rfl
      _ = r := mix_self _ _

theorem mid_cont {Y : Type*} [TopologicalSpace Y]
    {t s r : Y → I} (ht : Continuous t) (hs : Continuous s)
    (hr : Continuous r) : Continuous (fun z => mid (t z) (s z) (r z)) := by
  unfold mid
  apply Continuous.subtype_mk
  exact mix_cont ht (continuous_subtype_val.comp hs) (continuous_subtype_val.comp hr)

theorem interval_constant {A : Type*} (f : I → A)
    (h : ∀ t, ∀ᶠ u in 𝓝 t, f u = f t) : f 0 = f 1 := by
  by_contra he
  let U : Set I := {t | f t = f 0}
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    change ∀ᶠ u in 𝓝 t, f u = f 0
    exact (h t).mono fun _ hu => hu.trans ht
  have hc : IsOpen Uᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    change ∀ᶠ u in 𝓝 t, f u ≠ f 0
    exact (h t).mono fun _ hu e => ht (hu.symm.trans e)
  have hconn : IsPreconnected (Set.univ : Set I) := isPreconnected_univ
  have hcover : (Set.univ : Set I) ⊆ U ∪ Uᶜ := by
    intro t _
    exact Classical.em (t ∈ U)
  obtain ⟨t, ht⟩ := hconn U Uᶜ ho hc hcover
    ⟨0, Set.mem_univ _, rfl⟩ ⟨1, Set.mem_univ _, Ne.symm he⟩
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and] at ht
  exact ht.2 ht.1

theorem side_of_cut_near (x : S) (c : ℝ) (h : x.val.re ≠ c) :
    ∀ᶠ y in 𝓝 x, (y.val.re < c ↔ x.val.re < c) := by
  have hr : Continuous (fun z : S => z.val.re) :=
    Complex.continuous_re.comp continuous_subtype_val
  rcases lt_or_gt_of_ne h with hx | hx
  · have ho : IsOpen {z : S | z.val.re < c} := isOpen_lt hr continuous_const
    filter_upwards [ho.mem_nhds hx] with y hy
    exact iff_of_true hy hx
  · have ho : IsOpen {z : S | c < z.val.re} := isOpen_lt continuous_const hr
    filter_upwards [ho.mem_nhds hx] with y hy
    exact iff_of_false (not_lt_of_ge (le_of_lt hy)) (not_lt_of_ge hx.le)

def chosen (x : S) : Bool := Classical.choose (cover x)

section Transport

variable {G : Type*} [Group G]

/-- The four overlap components carry the identity and three given labels. -/
def label (L : Fin 3 → G) (x : S) : G :=
  if x.val.re < 1 then 1 else if x.val.re < 2 then L 0 else if x.val.re < 3 then L 1 else L 2

theorem label_base (L : Fin 3 → G) : label L basepoint = 1 := by
  norm_num [label, basepoint]

theorem label_near (L : Fin 3 → G) {x : S} (hx : Both x) :
    ∀ᶠ y in 𝓝 x, label L y = label L x := by
  have h := overlap_gap hx
  unfold gap at h
  simp only [lt_min_iff] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have e₁ : x.val.re ≠ 1 := sub_ne_zero.mp (abs_pos.mp h₁)
  have e₂ : x.val.re ≠ 2 := sub_ne_zero.mp (abs_pos.mp h₂)
  have e₃ : x.val.re ≠ 3 := sub_ne_zero.mp (abs_pos.mp h₃)
  filter_upwards [side_of_cut_near x 1 e₁, side_of_cut_near x 2 e₂,
    side_of_cut_near x 3 e₃] with y hy₁ hy₂ hy₃
  simp only [label, hy₁, hy₂, hy₃]

theorem label_interval (L : Fin 3 → G) {f : I → S} (hf : Continuous f)
    {s t : I} (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → Both (f u)) : label L (f s) = label L (f t) := by
  have hc : Continuous (fun u : I => f (mid u s t)) :=
    hf.comp (mid_cont continuous_id continuous_const continuous_const)
  have he := interval_constant (fun u : I => label L (f (mid u s t))) (by
    intro u
    have hu := mid_between u hst
    exact (hc.tendsto u).eventually (label_near L (h _ hu.1 hu.2)))
  simpa only [mid_zero, mid_one] using he

def weight (L : Fin 3 → G) (i : Bool) (x : S) : G := if i then label L x else 1

def delta (L : Fin 3 → G) (i : Bool) (x y : S) : G :=
  (weight L i y)⁻¹ * weight L i x

theorem delta_same (L : Fin 3 → G) (i : Bool) (x : S) :
    delta L i x x = 1 := by simp [delta]

theorem delta_comp (L : Fin 3 → G) (i : Bool) (x y z : S) :
    delta L i y z * delta L i x y = delta L i x z := by
  unfold delta
  rw [mul_assoc, mul_inv_cancel_left]

theorem delta_inv (L : Fin 3 → G) (i : Bool) (x y : S) :
    (delta L i x y)⁻¹ = delta L i y x := by
  unfold delta
  rw [mul_inv_rev, inv_inv]

theorem delta_agree (L : Fin 3 → G) {f : I → S} (hf : Continuous f) {s t : I}
    (hst : s ≤ t) (i j : Bool)
    (hi : ∀ u, s ≤ u → u ≤ t → side i (f u))
    (hj : ∀ u, s ≤ u → u ≤ t → side j (f u)) :
    delta L i (f s) (f t) = delta L j (f s) (f t) := by
  by_cases e : i = j
  · rw [e]
  have h := label_interval L hf hst
    (fun u hu hv => both_of_distinct (hi u hu hv) (hj u hu hv) e)
  cases i <;> cases j <;> simp [delta, weight, h]

def shift (L : Fin 3 → G) (x y : S) : G := delta L (chosen x) x y

theorem shift_same (L : Fin 3 → G) (x : S) : shift L x x = 1 := delta_same L _ _

theorem shift_near (L : Fin 3 → G) {i : Bool} {x : S} (hx : side i x) :
    ∀ᶠ y in 𝓝 x, shift L x y = delta L i x y := by
  have hj : side (chosen x) x := Classical.choose_spec (cover x)
  by_cases e : chosen x = i
  · exact Eventually.of_forall fun y => by rw [shift, e]
  filter_upwards [label_near L (both_of_distinct hj hx e)] with y hy
  have hd (j : Bool) : delta L j x y = 1 := by
    cases j <;> simp [delta, weight, hy]
  rw [shift, hd, hd]

/-- A subdivision into intervals contained in individual open sets. -/
inductive Travel {H : Type*} [Group H] (L : Fin 3 → H) (f : I → S) :
    I → I → H → Prop where
  | leg {s t : I} (hside : Bool) (ordered : s ≤ t)
      (inside : ∀ r, s ≤ r → r ≤ t → side hside (f r)) :
      Travel L f s t (delta L hside (f s) (f t))
  | join {s m t : I} {a b : H} :
      Travel L f s m a → Travel L f m t b → Travel L f s t (b * a)

variable {R : Fin 3 → G}

theorem Travel.ordered {f : I → S} {s t : I} {a : G}
    (p : Travel R f s t a) : s ≤ t := by
  induction p with
  | leg _ h _ => exact h
  | join _ _ h k => exact h.trans k

theorem Travel.cut {f : I → S} {s t : I} {a : G}
    (p : Travel R f s t a) {v : I} (hsv : s ≤ v) (hvt : v ≤ t) :
    ∃ b c, Travel R f s v b ∧ Travel R f v t c ∧ a = c * b := by
  induction p with
  | @leg s t i h H =>
    exact ⟨_, _, .leg i hsv (fun r hr hv => H r hr (hv.trans hvt)),
      .leg i hvt (fun r hv hr => H r (hsv.trans hv) hr), (delta_comp R i _ _ _).symm⟩
  | @join s m t a b p q ih jh =>
    rcases le_total v m with h | h
    · obtain ⟨l, r, pl, pr, e⟩ := ih hsv h
      exact ⟨l, b * r, pl, .join pr q, by rw [e, mul_assoc]⟩
    · obtain ⟨l, r, pl, pr, e⟩ := jh h hvt
      exact ⟨l * a, r, .join p pl, pr, by rw [e, mul_assoc]⟩

theorem Travel.in_sheet {f : I → S} {s t : I} {a : G}
    (p : Travel R f s t a) (hf : Continuous f) (i : Bool)
    (h : ∀ r, s ≤ r → r ≤ t → side i (f r)) : a = delta R i (f s) (f t) := by
  induction p with
  | @leg s t j hst H => exact delta_agree R hf hst j i H h
  | @join s m t a b p q ih jh =>
    rw [ih (fun r hr hm => h r hr (hm.trans q.ordered)),
      jh (fun r hm hr => h r (p.ordered.trans hm) hr), delta_comp]

theorem Travel.determinate {f : I → S} {s t : I} {a b : G}
    (p : Travel R f s t a) (q : Travel R f s t b) (hf : Continuous f) : a = b := by
  induction p generalizing b with
  | leg i _ H => exact (q.in_sheet hf i H).symm
  | @join s m t a c p₁ p₂ ih jh =>
    obtain ⟨l, r, pl, pr, e⟩ := q.cut p₁.ordered p₂.ordered
    have el : a = l := by
      apply ih
      exact pl
    have er : c = r := by
      apply jh
      exact pr
    rw [el, er, e]

theorem travel_exists (L : Fin 3 → G) {f : I → S} (hf : Continuous f) :
    ∃ a, Travel L f 0 1 a := by
  let Reach (t : I) := ∃ a, Travel L f 0 t a
  have extend (i : Bool) (u v : I) (huv : u ≤ v)
      (h : ∀ r, u ≤ r → r ≤ v → side i (f r)) : Reach u ↔ Reach v := by
    constructor
    · rintro ⟨a, p⟩
      exact ⟨_, .join p (.leg i huv h)⟩
    · rintro ⟨a, p⟩
      obtain ⟨b, _, q, _, _⟩ := p.cut (show (0 : I) ≤ u from u.property.1) huv
      exact ⟨b, q⟩
  have loc (t : I) : ∀ᶠ v in 𝓝 t, Reach v = Reach t := by
    obtain ⟨i, hi⟩ := cover (f t)
    have hN : {u : I | side i (f u)} ∈ 𝓝 t :=
      ((side_open i).preimage hf).mem_nhds hi
    obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp hN
    filter_upwards [Metric.ball_mem_nhds t hε] with v hv
    change dist (v : ℝ) (t : ℝ) < ε at hv
    rw [Real.dist_eq, abs_lt] at hv
    rcases le_total v t with hvt | htv
    · apply propext
      apply extend i v t hvt
      intro r hvr hrt
      apply hB
      change dist (r : ℝ) (t : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      have h₁ : (v : ℝ) ≤ r := hvr
      have h₂ : (r : ℝ) ≤ t := hrt
      constructor <;> linarith only [hε, hv.1, hv.2, h₁, h₂]
    · symm
      apply propext
      apply extend i t v htv
      intro r htr hrv
      apply hB
      change dist (r : ℝ) (t : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      have h₁ : (t : ℝ) ≤ r := htr
      have h₂ : (r : ℝ) ≤ v := hrv
      constructor <;> linarith only [hε, hv.1, hv.2, h₁, h₂]
  have hzero : Reach 0 := by
    obtain ⟨i, hi⟩ := cover (f 0)
    refine ⟨_, .leg i le_rfl ?_⟩
    intro r hl hr
    rw [le_antisymm hr hl]
    exact hi
  exact (interval_constant Reach loc).mp hzero

/-- Compactness keeps a subdivision interval inside its open set under
small changes of the homotopy parameter. -/
theorem stay_in_sheet {F : I × I → S} (hc : Continuous F)
    {u s t : I} (i : Bool)
    (h : ∀ r, s ≤ r → r ≤ t → side i (F (u, r))) :
    ∀ᶠ v in 𝓝 u, ∀ r, s ≤ r → r ≤ t → side i (F (v, r)) := by
  let B : Set (I × I) := (Prod.snd ⁻¹' Set.Icc s t) ∩ (F ⁻¹' {x | side i x})ᶜ
  have hB : IsClosed B :=
    (isClosed_Icc.preimage continuous_snd).inter ((side_open i).preimage hc).isClosed_compl
  have ho : IsOpen (Prod.fst '' B)ᶜ :=
    (hB.isCompact.image continuous_fst).isClosed.isOpen_compl
  have hu : u ∈ (Prod.fst '' B)ᶜ := by
    rintro ⟨⟨v, r⟩, ⟨⟨hl, hr⟩, hn⟩, he⟩
    change v = u at he
    subst v
    exact hn (h r hl hr)
  filter_upwards [ho.mem_nhds hu] with v hv
  intro r hl hr
  by_contra hn
  exact hv ⟨(v, r), ⟨⟨hl, hr⟩, hn⟩, rfl⟩

theorem Travel.stable {F : I × I → S} (hc : Continuous F)
    {u s t : I} {a : G} (p : Travel R (fun r => F (u, r)) s t a) :
    ∀ᶠ v in 𝓝 u, Travel R (fun r => F (v, r)) s t
      (shift R (F (u, t)) (F (v, t)) * a * (shift R (F (u, s)) (F (v, s)))⁻¹) := by
  have cv (r : I) : Continuous (fun v : I => F (v, r)) :=
    hc.comp (continuous_id.prodMk continuous_const)
  induction p with
  | @leg s t i hst H =>
    have near (r : I) (hr : side i (F (u, r))) :
        ∀ᶠ v in 𝓝 u, shift R (F (u, r)) (F (v, r)) =
          delta R i (F (u, r)) (F (v, r)) :=
      ((cv r).tendsto u).eventually (shift_near R hr)
    filter_upwards [stay_in_sheet hc i H, near t (H t hst le_rfl),
      near s (H s le_rfl hst)] with v hv ht hs
    rw [ht, hs, delta_comp, delta_inv, delta_comp]
    exact .leg i hst hv
  | @join s m t a b p q ih jh =>
    filter_upwards [ih, jh] with v hp hq
    have he (x y z c d : G) :
        z * (d * c) * x⁻¹ = (z * d * y⁻¹) * (y * c * x⁻¹) := by
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [he _ (shift R (F (u, m)) (F (v, m))) _ _ _]
    exact .join hp hq

def run (L : Fin 3 → G) {x y : S} (p : Path x y) : G :=
  Classical.choose (travel_exists L p.continuous)

theorem run_spec (L : Fin 3 → G) {x y : S} (p : Path x y) :
    Travel L p 0 1 (run L p) := Classical.choose_spec (travel_exists L p.continuous)

theorem run_sheet (L : Fin 3 → G) {x y : S} (p : Path x y) (i : Bool)
    (h : ∀ t, side i (p t)) : run L p = delta L i x y := by
  have he := (run_spec L p).in_sheet p.continuous i (fun t _ _ => h t)
  simpa only [p.source, p.target] using he

theorem run_homotopic (L : Fin 3 → G) {x y : S} {p q : Path x y}
    (h : p.Homotopic q) : run L p = run L q := by
  obtain ⟨H⟩ := h
  let F : I × I → S := fun z => H z
  have hc : Continuous F := H.continuous
  have c (s : I) : Continuous (fun t : I => F (s, t)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have h₀ (s : I) : F (s, 0) = x := by
    have e : F (s, 0) = p 0 := by
      apply H.prop' s
      simp
    exact e.trans p.source
  have h₁ (s : I) : F (s, 1) = y := by
    have e : F (s, 1) = p 1 := by
      apply H.prop' s
      simp
    exact e.trans p.target
  let w (s : I) := Classical.choose (travel_exists L (c s))
  have hw (s : I) : Travel L (fun t => F (s, t)) 0 1 (w s) :=
    Classical.choose_spec (travel_exists L (c s))
  have loc (s : I) : ∀ᶠ v in 𝓝 s, w v = w s := by
    filter_upwards [Travel.stable hc (hw s)] with v hv
    simp only [h₁, h₀, shift_same, inv_one, one_mul, mul_one] at hv
    exact (hw v).determinate hv (c v)
  have hp : Travel L (fun t => F (0, t)) 0 1 (run L p) := by
    have e : (fun t => F (0, t)) = (fun t => p t) := by
      funext t
      exact H.map_zero_left t
    rw [e]
    exact run_spec L p
  have hq : Travel L (fun t => F (1, t)) 0 1 (run L q) := by
    have e : (fun t => F (1, t)) = (fun t => q t) := by
      funext t
      exact H.map_one_left t
    rw [e]
    exact run_spec L q
  exact (hp.determinate (hw 0) (c 0)).trans
    ((interval_constant w loc).trans ((hw 1).determinate hq (c 1)))

theorem Travel.half {f g : I → S} {s t : I} {a : G}
    (p : Travel R f s t a) (k : I → I) (c : ℝ)
    (hk : ∀ t, (k t : ℝ) = ((t : ℝ) + c) / 2)
    (he : ∀ t, g (k t) = f t) : Travel R g (k s) (k t) a := by
  induction p with
  | @leg s t i hst H =>
    have hkt : k s ≤ k t := by
      change (k s : ℝ) ≤ (k t : ℝ)
      simp only [hk]
      linarith [show (s : ℝ) ≤ t from hst]
    rw [← he s, ← he t]
    refine .leg i hkt ?_
    intro v hl hr
    change (k s : ℝ) ≤ (v : ℝ) at hl
    change (v : ℝ) ≤ (k t : ℝ) at hr
    rw [hk] at hl hr
    have h₁ : (s : ℝ) ≤ 2 * (v : ℝ) - c := by linarith
    have h₂ : 2 * (v : ℝ) - c ≤ (t : ℝ) := by linarith
    let w : I := ⟨2 * (v : ℝ) - c, s.property.1.trans h₁, h₂.trans t.property.2⟩
    have hw : k w = v := by
      apply Subtype.ext
      rw [hk]
      change (2 * (v : ℝ) - c + c) / 2 = (v : ℝ)
      ring
    rw [← hw, he]
    exact H w h₁ h₂
  | join _ _ ih jh => exact .join ih jh

def lower (t : I) : I := ⟨(t : ℝ) / 2, by
  constructor <;> linarith [t.property.1, t.property.2]⟩
def upper (t : I) : I := ⟨((t : ℝ) + 1) / 2, by
  constructor <;> linarith [t.property.1, t.property.2]⟩

theorem at_target {x y : S} (p : Path x y) (u : I) (h : (u : ℝ) = 1) :
    p u = y := (congrArg p (Subtype.ext h : u = 1)).trans p.target

theorem trans_lower {x y z : S} (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (lower t) = p t := by
  rw [Path.trans_apply]
  split
  · apply congrArg p
    apply Subtype.ext
    simp only [lower]
    ring
  · rename_i h
    exfalso
    simp only [lower] at h
    linarith [t.property.2]

theorem trans_upper {x y z : S} (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (upper t) = q t := by
  rw [Path.trans_apply]
  split
  · rename_i h
    simp only [upper] at h
    have ht : (t : ℝ) = 0 := by linarith [t.property.1]
    have he : t = 0 := Subtype.ext ht
    refine (at_target p _ ?_).trans ((congrArg q he).trans q.source).symm
    norm_num [upper, ht]
  · apply congrArg q
    apply Subtype.ext
    simp only [upper]
    ring

theorem run_trans (L : Fin 3 → G) {x y z : S} (p : Path x y) (q : Path y z) :
    run L (p.trans q) = run L q * run L p := by
  have hp := (run_spec L p).half (g := fun t => (p.trans q) t) lower 0
    (by intro t; simp [lower]) (trans_lower p q)
  have hq := (run_spec L q).half (g := fun t => (p.trans q) t) upper 1
    (by intro t; rfl) (trans_upper p q)
  have e₀ : lower 0 = 0 := by
    apply Subtype.ext
    norm_num [lower]
  have em : lower 1 = upper 0 := by
    apply Subtype.ext
    norm_num [lower, upper]
  have e₁ : upper 1 = 1 := by
    apply Subtype.ext
    norm_num [upper]
  rw [e₀, em] at hp
  rw [e₁] at hq
  exact (run_spec L (p.trans q)).determinate (.join hp hq) (p.trans q).continuous

abbrev Based := Path.Homotopic.Quotient basepoint basepoint

def readBased (L : Fin 3 → G) (u : Based) : G :=
  Quotient.liftOn u (fun p : Path basepoint basepoint => run L p)
    (fun _ _ h => run_homotopic L h)

theorem readBased_mul (L : Fin 3 → G) (u v : Based) :
    readBased L (v.trans u) = readBased L u * readBased L v := by
  refine Quotient.inductionOn₂ u v ?_
  intro p q
  exact run_trans L q p

def realize (L : Fin 3 → G) : Loops →* G where
  toFun γ := readBased L γ.asHom
  map_one' := by
    change run L (Path.refl basepoint) = 1
    rw [run_sheet L (Path.refl basepoint) false (fun _ => base_side false), delta_same]
  map_mul' γ η := readBased_mul L γ.asHom η.asHom

end Transport

end Cuts

end ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy

end
