import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
open Filter Topology Set Metric
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

set_option maxHeartbeats 2400000

variable {a b : ℝ} {u v : ℝ → ℝ}

def strip (a b : ℝ) (u v : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ z.im ∈ Icc (u z.re) (v z.re)}

def openStrip (a b : ℝ) (u v : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (u z.re) (v z.re)}

/-- A rectangle or triangle with the same degenerate end fibers as the strip. -/
def roof (a b : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  min (if u a = v a then x-a else b-a) (if u b = v b then b-x else b-a)

def template (a b : ℝ) (u v : ℝ → ℝ) : Set ℂ :=
  strip a b (fun _ => 0) (roof a b u v)

def stripParam (u v : ℝ → ℝ) (x t : ℝ) : ℂ :=
  ⟨x, u x + t * (v x - u x)⟩

theorem strip_le (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ x ∈ Ioo a b, u x < v x) : ∀ x ∈ Icc a b, u x ≤ v x := by
  rw [← closure_Ioo hab.ne] at hu hv ⊢
  exact fun _ hx => le_on_closure (fun x hx => (h x hx).le) hu hv hx

private lemma continuous_roof (a b : ℝ) (u v : ℝ → ℝ) : Continuous (roof a b u v) := by
  unfold roof
  by_cases h₁ : u a = v a <;> by_cases h₂ : u b = v b <;>
    simp only [h₁,h₂,ite_true,ite_false] <;> fun_prop

private lemma roof_pos (hab : a < b) {x : ℝ} (hx : x ∈ Ioo a b) :
    0 < roof a b u v x := by
  unfold roof
  apply lt_min
  · split <;> exact sub_pos.mpr (by first | exact hx.1 | exact hab)
  · split <;> exact sub_pos.mpr (by first | exact hx.2 | exact hab)

private lemma roof_zero_iff (hab : a < b) (h : ∀ x ∈ Ioo a b, u x < v x)
    {x : ℝ} (hx : x ∈ Icc a b) : roof a b u v x = 0 ↔ u x = v x := by
  rcases hx.1.eq_or_lt with ha|ha
  · subst x
    have ht := sub_pos.mpr hab
    by_cases e : u a = v a
    · simp [roof,e,min_eq_left ht.le]
    · simp [roof,e,ht.ne']
  rcases hx.2.eq_or_lt with hb|hb
  · subst x
    have ht := sub_pos.mpr hab
    by_cases e : u b = v b
    · simp [roof,e,min_eq_right ht.le]
    · simp [roof,e,ht.ne']
  have ho : x ∈ Ioo a b := ⟨ha,hb⟩
  exact iff_of_false (roof_pos (u := u) (v := v) hab ho).ne' (h x ho).ne

abbrev StripBox (a b : ℝ) := ↥(Icc a b) × ↥(Icc (0:ℝ) 1)

def paramOnBox (a b : ℝ) (u v : ℝ → ℝ) (q : StripBox a b) :=
  stripParam u v q.1 q.2

private lemma continuous_param (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) : Continuous (paramOnBox a b u v) := by
  have hx : Continuous (fun q : StripBox a b => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun q : StripBox a b => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hl := hu.comp_continuous hx (fun q => q.1.property)
  have hh := hv.comp_continuous hx (fun q => q.1.property)
  have h := (Complex.continuous_ofReal.comp hx).add
    ((Complex.continuous_ofReal.comp (hl.add (ht.mul (hh.sub hl)))).mul (continuous_const (y := Complex.I)))
  convert h using 1
  funext q
  exact (Complex.re_add_im (paramOnBox a b u v q)).symm

theorem param_range (h : ∀ x ∈ Icc a b, u x ≤ v x) :
    range (paramOnBox a b u v) = strip a b u v := by
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨x,hx⟩,⟨t,ht⟩⟩,rfl⟩
    refine ⟨hx,?_⟩
    change u x ≤ u x + t * (v x - u x) ∧ u x + t * (v x - u x) ≤ v x
    have hp := sub_nonneg.mpr (h x hx)
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg ht.1 hp)
    · linarith only [mul_le_of_le_one_left hp ht.2]
  · intro z hz
    obtain ⟨hx,hy⟩ := hz
    rcases (h z.re hx).eq_or_lt with e|e
    · refine ⟨⟨⟨z.re,hx⟩,⟨0,le_rfl,zero_le_one⟩⟩,Complex.ext rfl ?_⟩
      change u z.re + 0 * _ = z.im
      simpa only [zero_mul,add_zero] using (le_antisymm hy.1 (hy.2.trans e.ge))
    let t := (z.im - u z.re) / (v z.re - u z.re)
    have ht : t ∈ Icc (0:ℝ) 1 := by
      exact ⟨div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr e.le),
        (div_le_one (sub_pos.mpr e)).mpr (by linarith only [hy.2])⟩
    refine ⟨⟨⟨z.re,hx⟩,⟨t,ht⟩⟩,Complex.ext rfl ?_⟩
    change u z.re + t * (v z.re - u z.re) = z.im
    unfold t
    rw [div_mul_cancel₀ _ (sub_pos.mpr e).ne']
    ring

theorem strip_compact (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (h : ∀ x ∈ Ioo a b, u x < v x) :
    IsCompact (strip a b u v) := by
  rw [← param_range (strip_le hab hu hv h)]
  exact isCompact_range (continuous_param hu hv)

private lemma param_eq_iff (p q : StripBox a b) :
    paramOnBox a b u v p = paramOnBox a b u v q ↔
      p.1 = q.1 ∧ (u p.1 = v p.1 ∨ p.2 = q.2) := by
  rcases p with ⟨x,s⟩
  rcases q with ⟨y,t⟩
  change stripParam u v x s = stripParam u v y t ↔ x = y ∧ (u x = v x ∨ s = t)
  constructor
  · intro h
    have he : x = y := Subtype.ext (congrArg Complex.re h)
    subst y
    refine ⟨rfl,?_⟩
    have hm : u x + s * (v x - u x) = u x + t * (v x - u x) := congrArg Complex.im h
    by_cases hd : v x - u x = 0
    · exact Or.inl (sub_eq_zero.mp hd).symm
    exact Or.inr (Subtype.ext (mul_right_cancel₀ hd (add_left_cancel hm)))
  · rintro ⟨rfl,h|rfl⟩
    · simp [stripParam,h]
    · rfl

private theorem homeoFromBox {P : Type} [TopologicalSpace P] [CompactSpace P]
    {f g : P → ℂ} {A B : Set ℂ} (hf : Continuous f) (hg : Continuous g)
    (ha : range f = A) (hb : range g = B) (he : ∀ p q, f p = f q ↔ g p = g q) :
    ∃ H : A ≃ₜ B, ∀ p, ∀ x : A, x.val = f p → (H x).val = g p := by
  subst A B
  let F := Set.rangeFactorization f
  let G := Set.rangeFactorization g
  have cf : Continuous F := hf.subtype_mk _
  have cg : Continuous G := hg.subtype_mk _
  have sf : Function.Surjective F := Set.rangeFactorization_surjective
  have sg : Function.Surjective G := Set.rangeFactorization_surjective
  choose r hr using fun x => sf x
  choose s hs using fun y => sg y
  let h : range f → range g := G ∘ r
  let k : range g → range f := F ∘ s
  have hp (p : P) : h (F p) = G p :=
    Subtype.ext ((he _ _).mp (congrArg Subtype.val (hr (F p))))
  have hq (p : P) : k (G p) = F p :=
    Subtype.ext ((he _ _).mpr (congrArg Subtype.val (hs (G p))))
  have hc : Continuous h :=
    (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr (by rw [show h ∘ F = G from funext hp]; exact cg)
  have kc : Continuous k :=
    (cg.isClosedMap.isQuotientMap cg sg).continuous_iff.mpr (by rw [show k ∘ G = F from funext hq]; exact cf)
  let H : range f ≃ₜ range g :=
    { toFun := h
      invFun := k
      left_inv := fun x => by obtain ⟨p,rfl⟩ := sf x; rw [hp,hq]
      right_inv := fun y => by obtain ⟨p,rfl⟩ := sg y; rw [hq,hp]
      continuous_toFun := hc
      continuous_invFun := kc }
  refine ⟨H,fun p x hx => ?_⟩
  rw [show x = F p from Subtype.ext hx]
  exact congrArg Subtype.val (hp p)

theorem stripParam_open (h : ∀ x ∈ Ioo a b, u x < v x) (x t : ℝ) :
    stripParam u v x t ∈ openStrip a b u v ↔ x ∈ Ioo a b ∧ t ∈ Ioo (0:ℝ) 1 := by
  change x ∈ Ioo a b ∧ u x + t * (v x - u x) ∈ Ioo (u x) (v x) ↔ _
  by_cases hx : x ∈ Ioo a b
  · have hp := sub_pos.mpr (h x hx)
    simp only [hx,true_and,mem_Ioo]
    constructor
    · rintro ⟨hu,hv⟩
      constructor
      · exact (mul_pos_iff_of_pos_right hp).mp (by linarith)
      · exact (mul_lt_mul_iff_left₀ hp).mp (by linarith)
    · rintro ⟨h₀,h₁⟩
      exact ⟨lt_add_of_pos_right _ (mul_pos h₀ hp), by linarith [mul_lt_of_lt_one_left hp h₁]⟩
  · simp [hx]

/-- Vertical interpolation includes the two horizontal graphs and both end segments.
A collapsed end is represented by a constant vertical segment. -/
theorem strip_homeo (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ x ∈ Ioo a b, u x < v x) :
    ∃ H : ↥(template a b u v) ≃ₜ ↥(strip a b u v),
      (∀ x ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ↥(template a b u v),
        z.val = stripParam (fun _ => 0) (roof a b u v) x t →
          (H z).val = stripParam u v x t) ∧
      (∀ z, (H z).val.re = z.val.re) ∧
      ∀ z, (H z).val ∈ openStrip a b u v ↔
        z.val ∈ openStrip a b (fun _ => 0) (roof a b u v) := by
  let r := roof a b u v
  let l : ℝ → ℝ := fun _ => 0
  have hl : ContinuousOn l (Icc a b) := continuousOn_const
  have hr : ContinuousOn r (Icc a b) := (continuous_roof a b u v).continuousOn
  have hp : ∀ x ∈ Ioo a b, l x < r x := fun _ hx => roof_pos hab hx
  have he (p q : StripBox a b) :
      paramOnBox a b l r p = paramOnBox a b l r q ↔
      paramOnBox a b u v p = paramOnBox a b u v q := by
    rw [param_eq_iff, param_eq_iff]
    have hh : l p.1 = r p.1 ↔ u p.1 = v p.1 := eq_comm.trans (roof_zero_iff hab h p.1.property)
    rw [hh]
  have hsrc : range (paramOnBox a b l r) = template a b u v := param_range (strip_le hab hl hr hp)
  obtain ⟨H,hH⟩ := homeoFromBox (continuous_param hl hr) (continuous_param hu hv)
    hsrc (param_range (strip_le hab hu hv h)) he
  refine ⟨H,?_,?_,?_⟩
  · intro x hx t ht z hz
    exact hH (⟨x,hx⟩,⟨t,ht⟩) z hz
  · intro z
    obtain ⟨p,heq⟩ := (show z.val ∈ range (paramOnBox a b l r) by rw [hsrc]; exact z.property)
    rw [hH p z heq.symm, ← heq]
    rfl
  · intro z
    obtain ⟨p,heq⟩ := (show z.val ∈ range (paramOnBox a b l r) by rw [hsrc]; exact z.property)
    rw [hH p z heq.symm, ← heq]
    exact (stripParam_open h _ _).trans (stripParam_open hp _ _).symm

/-- The strict inequalities describe exactly the ambient interior, even when
one or both of the two end segments are reduced to a point. -/
theorem strip_interior (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    interior (strip a b u v) = openStrip a b u v := by
  ext z
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro hz
    have step (w : ℂ) : ∃ t : ℝ, 0 < t ∧ z + t • w ∈ strip a b u v := by
      have hc : Continuous (fun t : ℝ => z + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hs : ∀ᶠ t in 𝓝 (0:ℝ), z + t • w ∈ strip a b u v :=
        hc.continuousAt (by simpa only [zero_smul,add_zero] using hz)
      have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), z + t • w ∈ strip a b u v :=
        hs.filter_mono nhdsWithin_le_nhds
      have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
      exact (hp.and ht).exists
    obtain ⟨s,hs,h₁⟩ := step (-1)
    obtain ⟨t,ht,h₂⟩ := step 1
    obtain ⟨r,hr,h₃⟩ := step (-Complex.I)
    obtain ⟨q,hq,h₄⟩ := step Complex.I
    change z.re ∈ Ioo a b ∧ z.im ∈ Ioo (u z.re) (v z.re)
    simp only [strip,mem_ofPred_eq,mem_Icc,Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,Complex.one_re,Complex.one_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,smul_eq_mul,mul_zero,neg_zero,add_zero] at h₁ h₂ h₃ h₄
    exact ⟨⟨by linarith [h₁.1.1],by linarith [h₂.1.2]⟩,by linarith [h₃.2.1],by linarith [h₄.2.2]⟩
  · rintro ⟨hx,hy⟩
    have hm : Icc a b ∈ 𝓝 z.re := Icc_mem_nhds hx.1 hx.2
    have h₁ : ContinuousAt (u ∘ Complex.re) z :=
      (hu.continuousAt hm).comp Complex.continuous_re.continuousAt
    have h₂ : ContinuousAt (v ∘ Complex.re) z :=
      (hv.continuousAt hm).comp Complex.continuous_re.continuousAt
    have hl := h₁.eventually_lt Complex.continuous_im.continuousAt hy.1
    have hr := Complex.continuous_im.continuousAt.eventually_lt h₂ hy.2
    filter_upwards [Complex.continuous_re.continuousAt hm,hl,hr] with w hw hlw hrw
    exact ⟨hw,hlw.le,hrw.le⟩

theorem strip_frontier (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (h : ∀ x ∈ Ioo a b, u x < v x) :
    frontier (strip a b u v) = strip a b u v \ openStrip a b u v := by
  rw [← closure_sdiff_interior, (strip_compact hab hu hv h).isClosed.closure_eq, strip_interior hu hv]

theorem template_convex (a b : ℝ) (u v : ℝ → ℝ) : Convex ℝ (template a b u v) := by
  intro z hz w hw s t hs ht he
  obtain ⟨⟨hz₁,hz₂⟩,hz₃,hz₄⟩ := hz
  obtain ⟨⟨hw₁,hw₂⟩,hw₃,hw₄⟩ := hw
  have av {p q r : ℝ} (h₁ : p ≤ r) (h₂ : q ≤ r) : s*p + t*q ≤ r := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₂ ht,
      congrArg (fun a : ℝ => a*r) he]
  have ax : a ≤ s*z.re + t*w.re := by
    nlinarith [mul_le_mul_of_nonneg_left hz₁ hs,mul_le_mul_of_nonneg_left hw₁ ht,
      congrArg (fun c : ℝ => c*a) he]
  have ai : 0 ≤ s*z.im + t*w.im := add_nonneg (mul_nonneg hs hz₃) (mul_nonneg ht hw₃)
  change (s • z + t • w).re ∈ Icc a b ∧ (s • z + t • w).im ∈ Icc 0 (roof a b u v _)
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  refine ⟨⟨ax,av hz₂ hw₂⟩,ai,?_⟩
  simp only [roof,le_min_iff] at hz₄ hw₄ ⊢
  constructor
  · by_cases l : u a = v a
    · simp only [l,ite_true] at hz₄ hw₄ ⊢
      nlinarith [mul_le_mul_of_nonneg_left hz₄.1 hs,mul_le_mul_of_nonneg_left hw₄.1 ht,
        congrArg (fun c : ℝ => c*a) he]
    simp only [l,ite_false] at hz₄ hw₄ ⊢
    exact av hz₄.1 hw₄.1
  · by_cases r : u b = v b
    · simp only [r,ite_true] at hz₄ hw₄ ⊢
      nlinarith [mul_le_mul_of_nonneg_left hz₄.2 hs,mul_le_mul_of_nonneg_left hw₄.2 ht,
        congrArg (fun c : ℝ => c*b) he]
    simp only [r,ite_false] at hz₄ hw₄ ⊢
    exact av hz₄.2 hw₄.2

theorem template_disk (hab : a < b) (u v : ℝ → ℝ) :
    ∃ H : ℂ ≃ₜ ℂ, H '' template a b u v = closedBall 0 1 ∧
      H '' openStrip a b (fun _ => 0) (roof a b u v) = ball 0 1 ∧
      H '' frontier (template a b u v) = sphere 0 1 := by
  have hc : ContinuousOn (roof a b u v) (Icc a b) := (continuous_roof a b u v).continuousOn
  have hr (x : ℝ) (hx : x ∈ Ioo a b) : 0 < roof a b u v x := roof_pos hab hx
  have ht : IsCompact (template a b u v) := strip_compact hab continuousOn_const hc hr
  have hi : interior (template a b u v) = openStrip a b (fun _ => 0) (roof a b u v) :=
    strip_interior continuousOn_const hc
  have hn : (interior (template a b u v)).Nonempty := by
    rw [hi]
    obtain ⟨x,hx,hx'⟩ := exists_between hab
    obtain ⟨y,hy,hy'⟩ := exists_between (hr x ⟨hx,hx'⟩)
    exact ⟨⟨x,y⟩,⟨hx,hx'⟩,hy,hy'⟩
  obtain ⟨H,h₁,h₂,h₃⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (template_convex a b u v) hn ht.isBounded
  rw [hi] at h₁
  rw [ht.isClosed.closure_eq] at h₂
  exact ⟨H,h₂,h₁,h₃⟩

/-- Counterclockwise parameters, beginning at the lower left.
A degenerate right or left segment is kept with its constant parameter. -/
def sideCoords (a b : ℝ) : Fin 4 → ℝ → ℝ × ℝ
  | 0, s => (a+s*(b-a),0)
  | 1, s => (b,s)
  | 2, s => (a+(1-s)*(b-a),1)
  | 3, s => (a,1-s)

def stripSide (a b : ℝ) (u v : ℝ → ℝ) (i : Fin 4) (s : ℝ) : ℂ :=
  stripParam u v (sideCoords a b i s).1 (sideCoords a b i s).2

private lemma sideCoords_mem (hab : a < b) (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (sideCoords a b i s).1 ∈ Icc a b ∧ (sideCoords a b i s).2 ∈ Icc (0:ℝ) 1 ∧
    ¬ ((sideCoords a b i s).1 ∈ Ioo a b ∧ (sideCoords a b i s).2 ∈ Ioo (0:ℝ) 1) := by
  have hc : 1-s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a + t*(b-a) ∈ Icc a b :=
    ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hab.le)),
      by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hab.le) ht.2]⟩
  fin_cases i
  · exact ⟨hf _ hs,⟨le_rfl,zero_le_one⟩, fun h => (lt_irrefl (0:ℝ)) h.2.1⟩
  · exact ⟨⟨hab.le,le_rfl⟩,hs,fun h => (lt_irrefl b) h.1.2⟩
  · exact ⟨hf _ hc,⟨zero_le_one,le_rfl⟩,fun h => (lt_irrefl (1:ℝ)) h.2.2⟩
  · exact ⟨⟨le_rfl,hab.le⟩,hc,fun h => (lt_irrefl a) h.1.1⟩

private lemma sideCoords_cover (hab : a < b) {x t : ℝ} (hx : x ∈ Icc a b)
    (ht : t ∈ Icc (0:ℝ) 1) (h : ¬ (x ∈ Ioo a b ∧ t ∈ Ioo (0:ℝ) 1)) :
    ∃ i : Fin 4, ∃ s ∈ Icc (0:ℝ) 1, sideCoords a b i s = (x,t) := by
  rcases hx.1.eq_or_lt with ha|ha
  · exact ⟨3,1-t,⟨by linarith [ht.2], by linarith [ht.1]⟩,
      Prod.ext ha (show 1-(1-t)=t by ring)⟩
  rcases hx.2.eq_or_lt with hb|hb
  · exact ⟨1,t,ht,Prod.ext hb.symm rfl⟩
  let s := (x-a)/(b-a)
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (by linarith)⟩
  have he : a + s * (b-a) = x := by
    unfold s
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  rcases ht.1.eq_or_lt with h₀|h₀
  · exact ⟨0,s,hs,Prod.ext he h₀⟩
  rcases ht.2.eq_or_lt with h₁|h₁
  · refine ⟨2,1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,Prod.ext ?_ h₁.symm⟩
    change a + (1-(1-s))*(b-a) = x
    rw [sub_sub_cancel]
    exact he
  exact (h ⟨⟨ha,hb⟩,h₀,h₁⟩).elim

theorem strip_frontier_iff (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ x ∈ Ioo a b, u x < v x) (z : ℂ) :
    z ∈ frontier (strip a b u v) ↔
      ∃ i : Fin 4, ∃ s ∈ Icc (0:ℝ) 1, stripSide a b u v i s = z := by
  rw [strip_frontier hab hu hv h, ← param_range (strip_le hab hu hv h)]
  constructor
  · rintro ⟨⟨p,rfl⟩,hp⟩
    have hneg := mt (stripParam_open h p.1 p.2).mpr hp
    obtain ⟨i,s,hs,he⟩ := sideCoords_cover hab p.1.property p.2.property hneg
    refine ⟨i,s,hs,?_⟩
    unfold stripSide
    rw [he]
    rfl
  · rintro ⟨i,s,hs,rfl⟩
    obtain ⟨hx,ht,hn⟩ := sideCoords_mem hab i hs
    exact ⟨⟨(⟨_,hx⟩,⟨_,ht⟩),rfl⟩,mt (stripParam_open h _ _).mp hn⟩

theorem stripSide_continuous (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (i : Fin 4) :
    ContinuousOn (stripSide a b u v i) (Icc 0 1) := by
  have hc : Continuous (sideCoords a b i) := by
    fin_cases i
    · change Continuous fun s : ℝ => (a+s*(b-a),(0:ℝ))
      fun_prop
    · change Continuous fun s : ℝ => (b,s)
      fun_prop
    · change Continuous fun s : ℝ => (a+(1-s)*(b-a),(1:ℝ))
      fun_prop
    · change Continuous fun s : ℝ => (a,1-s)
      fun_prop
  let p := fun s : ↥(Icc (0:ℝ) 1) =>
    ((⟨_,(sideCoords_mem hab i s.property).1⟩,⟨_,(sideCoords_mem hab i s.property).2.1⟩) : StripBox a b)
  have hcp : Continuous p := ((hc.comp continuous_subtype_val).fst.subtype_mk _).prodMk
    ((hc.comp continuous_subtype_val).snd.subtype_mk _)
  exact continuousOn_iff_continuous_domRestrict.mpr ((continuous_param hu hv).comp hcp)

theorem stripSide_join (a b : ℝ) (u v : ℝ → ℝ) (i : Fin 4) :
    stripSide a b u v i 1 = stripSide a b u v (i+1) 0 := by
  suffices he : sideCoords a b i 1 = sideCoords a b (i+1) 0 by
    unfold stripSide
    rw [he]
  fin_cases i
  · change (a+1*(b-a), (0:ℝ)) = (b,0)
    simp
  · change (b,(1:ℝ)) = (a+(1-0)*(b-a),1)
    simp
  · change (a+(1-1)*(b-a),(1:ℝ)) = (a,1-0)
    simp
  · change (a,1-(1:ℝ)) = (a+0*(b-a),0)
    simp

theorem strip_side_homeo (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ x ∈ Ioo a b, u x < v x) :
    ∃ H : ↥(template a b u v) ≃ₜ ↥(strip a b u v),
      (∀ z, (H z).val ∈ interior (strip a b u v) ↔ z.val ∈ interior (template a b u v)) ∧
      ∀ i : Fin 4, ∀ s ∈ Icc (0:ℝ) 1, ∀ z : ↥(template a b u v),
        z.val = stripSide a b (fun _ => 0) (roof a b u v) i s →
          (H z).val = stripSide a b u v i s := by
  obtain ⟨H,he,_,hi⟩ := strip_homeo hab hu hv h
  refine ⟨H,?_,?_⟩
  · intro z
    unfold template
    rw [strip_interior hu hv,strip_interior continuousOn_const (continuous_roof a b u v).continuousOn]
    exact hi z
  · intro i s hs z hz
    obtain ⟨hx,ht,_⟩ := sideCoords_mem hab i hs
    exact he _ hx _ ht z hz

/-- The closed curvilinear strip is a topological disk. The strict interior
corresponds to the open unit ball and the ambient frontier to its circle. -/
theorem strip_disk (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ x ∈ Ioo a b, u x < v x) :
    ∃ e : ↥(strip a b u v) ≃ₜ ↥(closedBall (0:ℂ) 1),
      (∀ z, (e z).val ∈ ball 0 1 ↔ z.val ∈ openStrip a b u v) ∧
      ∀ z, (e z).val ∈ sphere 0 1 ↔ z.val ∈ frontier (strip a b u v) := by
  obtain ⟨H,_,_,hi⟩ := strip_homeo hab hu hv h
  obtain ⟨T,hT,hB,_⟩ := template_disk hab u v
  let e := H.symm.trans ((T.image (template a b u v)).trans (Homeomorph.setCongr hT))
  have he (z : ↥(strip a b u v)) : (e z).val ∈ ball 0 1 ↔ z.val ∈ openStrip a b u v := by
    change T (H.symm z).val ∈ ball 0 1 ↔ _
    rw [← hB]
    have h' := hi (H.symm z)
    rw [H.apply_symm_apply] at h'
    refine Iff.trans ?_ h'.symm
    constructor
    · rintro ⟨x,hx,hx'⟩
      rwa [← T.injective hx']
    · exact fun hz => ⟨_,hz,rfl⟩
  refine ⟨e,he,?_⟩
  intro z
  rw [strip_frontier hab hu hv h, Set.mem_sdiff, and_iff_right z.property, ← he z,
    mem_sphere,mem_ball,not_lt]
  exact ⟨fun h => h.ge,fun h => le_antisymm (mem_closedBall.mp (e z).property) h⟩

/-- The filling is the ambient closure of its open part. -/
theorem closure_openStrip (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ x ∈ Ioo a b, u x < v x) :
    closure (openStrip a b u v) = strip a b u v := by
  apply Subset.antisymm
  · rw [← strip_interior hu hv]
    exact closure_minimal interior_subset (strip_compact hab hu hv h).isClosed
  let F := fun q : ℝ × ℝ => stripParam u v q.1 q.2
  let S := Ioo a b ×ˢ Ioo (0:ℝ) 1
  have hs : closure S = Icc a b ×ˢ Icc (0:ℝ) 1 := by
    unfold S
    rw [closure_prod_eq,closure_Ioo hab.ne,closure_Ioo zero_ne_one]
  have hm : MapsTo F S (openStrip a b u v) := fun z hz => (stripParam_open h z.1 z.2).mpr hz
  have hc : ContinuousOn F (closure S) := by
    rw [hs]
    have hx : ContinuousOn Prod.fst (Icc a b ×ˢ Icc (0:ℝ) 1) := continuous_fst.continuousOn
    have ht : ContinuousOn Prod.snd (Icc a b ×ˢ Icc (0:ℝ) 1) := continuous_snd.continuousOn
    have hl := hu.comp hx (fun _ hx => hx.1)
    have hh := hv.comp hx (fun _ hx => hx.1)
    have he : ContinuousOn (fun z : ℝ × ℝ =>
        ((z.1 : ℂ) + ((u z.1 + z.2 * (v z.1 - u z.1) : ℝ) : ℂ) * Complex.I))
        (Icc a b ×ˢ Icc (0:ℝ) 1) :=
      (Complex.continuous_ofReal.comp_continuousOn hx).add
        ((Complex.continuous_ofReal.comp_continuousOn (hl.add (ht.mul (hh.sub hl)))).mul
          continuousOn_const)
    exact he.congr (fun z _ => (Complex.re_add_im (F z)).symm)
  rw [← param_range (strip_le hab hu hv h)]
  rintro _ ⟨p,rfl⟩
  have hmem : (p.1.val,p.2.val) ∈ closure S := by rw [hs]; exact ⟨p.1.property,p.2.property⟩
  exact hm.closure_of_continuousOn hc hmem

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
