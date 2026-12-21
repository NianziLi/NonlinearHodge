import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Open convex sets and moving strips in the plane

An increasing coordinate sends the whole real line to (0,1). This makes
the uppermost and lowermost strips finite in the same coordinate as all
of the intermediate ones.
-/

noncomputable section
open Set Topology

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Vertical

private def r : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph

def height (x : ℝ) : ℝ := ((r x).val + 1) / 2

theorem height_mem (x : ℝ) : height x ∈ Ioo (0 : ℝ) 1 := by
  have h := (r x).property
  unfold height
  constructor <;> linarith [h.1, h.2]

theorem height_mono : StrictMono height := by
  intro x y h
  have he : (r x).val < (r y).val := (orderIsoIooNegOneOne ℝ).strictMono h
  unfold height
  linarith

@[fun_prop]
theorem continuous_height : Continuous height := by unfold height; fun_prop

private def back (x : Ioo (0 : ℝ) 1) : ℝ :=
  r.symm ⟨2 * x.val - 1, by constructor <;> linarith [x.property.1, x.property.2]⟩

@[fun_prop]
private theorem continuous_back : Continuous back := by unfold back; fun_prop

private theorem height_back (x : Ioo (0 : ℝ) 1) : height (back x) = x.val := by
  rw [height, back, r.apply_symm_apply]
  dsimp
  ring

private theorem interpolate_mem {a b : ℝ} (h : a < b) (t : ℝ) :
    a + (b-a)*height t ∈ Ioo a b := by
  have ht := height_mem t
  constructor <;> nlinarith [ht.1, ht.2]

private def stretch (a b t : ℝ) (hl : 0 ≤ a) (hr : b ≤ 1) (h : a < b) : ℝ :=
  back ⟨a + (b-a)*height t, lt_of_le_of_lt hl (interpolate_mem h t).1,
    lt_of_lt_of_le (interpolate_mem h t).2 hr⟩

private theorem stretch_mem {a b : ℝ} (hl : 0 ≤ a) (hr : b ≤ 1) (h : a < b) (t : ℝ) :
    height (stretch a b t hl hr h) ∈ Ioo a b := by
  rw [stretch, height_back]
  exact interpolate_mem h t

private def shrink (a b y : ℝ) (hy : height y ∈ Ioo a b) : ℝ :=
  back ⟨(height y - a)/(b-a), by
    have hd := sub_pos.mpr (hy.1.trans hy.2)
    exact ⟨div_pos (sub_pos.mpr hy.1) hd, (div_lt_one hd).mpr (sub_lt_sub_right hy.2 _)⟩⟩

private theorem shrink_stretch {a b : ℝ} (hl : 0 ≤ a) (hr : b ≤ 1) (h : a < b) (t : ℝ) :
    shrink a b (stretch a b t hl hr h) (stretch_mem hl hr h t) = t := by
  apply height_mono.injective
  rw [shrink, height_back]
  change (height (stretch a b t hl hr h) - a) / (b-a) = height t
  rw [stretch, height_back]
  dsimp
  exact (div_eq_iff (sub_ne_zero.mpr h.ne')).mpr (by ring)

private theorem stretch_shrink {a b y : ℝ} (hl : 0 ≤ a) (hr : b ≤ 1) (h : a < b)
    (hy : height y ∈ Ioo a b) : stretch a b (shrink a b y hy) hl hr h = y := by
  apply height_mono.injective
  rw [stretch, height_back]
  change a + (b-a)*height (shrink a b y hy) = height y
  rw [shrink, height_back]
  dsimp
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  ring

/-- Every nonempty open convex base cell is a line, including unbounded cells. -/
def openBase {I : Set ℝ} (ho : IsOpen I) (hc : Convex ℝ I) (hn : I.Nonempty) :
    ℝ ≃ₜ I := by
  let J := height '' I
  have hj : J.Nonempty := hn.image _
  have h₀ : (0 : ℝ) ∈ lowerBounds J := by
    rintro _ ⟨y, _, rfl⟩
    exact (height_mem y).1.le
  have h₁ : (1 : ℝ) ∈ upperBounds J := by
    rintro _ ⟨y, _, rfl⟩
    exact (height_mem y).2.le
  let a := sInf J
  let b := sSup J
  have hl : 0 ≤ a := le_csInf hj h₀
  have hr : b ≤ 1 := csSup_le hj h₁
  have he (x : ℝ) : x ∈ I ↔ height x ∈ Ioo a b := by
    constructor
    · intro hx
      obtain ⟨y,z,⟨hy,hz⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
      obtain ⟨v,hv,hvx⟩ := exists_between hy
      obtain ⟨w,hxw,hw⟩ := exists_between hz
      have hv' : height v ∈ J := ⟨v, hsub ⟨hv, hvx.trans hz⟩, rfl⟩
      have hw' : height w ∈ J := ⟨w, hsub ⟨hy.trans hxw, hw⟩, rfl⟩
      exact ⟨(csInf_le ⟨0,h₀⟩ hv').trans_lt (height_mono hvx),
        (height_mono hxw).trans_le (le_csSup ⟨1,h₁⟩ hw')⟩
    · intro hx
      obtain ⟨_, ⟨v,hv,rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hj hx.1
      obtain ⟨_, ⟨w,hw,rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hj hx.2
      exact hc.ordConnected.out hv hw ⟨(height_mono.lt_iff_lt.mp hlt).le,
        (height_mono.lt_iff_lt.mp hgt).le⟩
  have h : a < b := by
    obtain ⟨x,hx⟩ := hn
    exact ((he x).mp hx).1.trans ((he x).mp hx).2
  exact {
    toFun := fun t => ⟨stretch a b t hl hr h, (he _).mpr (stretch_mem hl hr h t)⟩
    invFun := fun y => shrink a b y.val ((he _).mp y.property)
    left_inv := fun t => shrink_stretch hl hr h t
    right_inv := fun y => Subtype.ext (stretch_shrink hl hr h ((he _).mp y.property))
    continuous_toFun := by unfold stretch; fun_prop
    continuous_invFun := by unfold shrink; fun_prop
  }

def band (I : Set ℝ) (f g : ℝ → ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ I ∧ height p.2 ∈ Ioo (f p.1) (g p.1)}

def bandHomeo {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hl : ∀ x ∈ I, 0 ≤ f x) (hr : ∀ x ∈ I, g x ≤ 1)
    (h : ∀ x ∈ I, f x < g x) : (I × ℝ) ≃ₜ band I f g where
  toFun p := ⟨(p.1.val, stretch _ _ p.2 (hl _ p.1.property) (hr _ p.1.property)
      (h _ p.1.property)), p.1.property, stretch_mem (hl _ p.1.property) (hr _ p.1.property)
      (h _ p.1.property) p.2⟩
  invFun q := (⟨q.val.1, q.property.1⟩, shrink _ _ _ q.property.2)
  left_inv p := Prod.ext rfl (shrink_stretch (hl _ p.1.property) (hr _ p.1.property)
    (h _ p.1.property) p.2)
  right_inv q := Subtype.ext (Prod.ext rfl (stretch_shrink (hl _ q.property.1)
    (hr _ q.property.1) (h _ q.property.1) q.property.2))
  continuous_toFun := by
    have h₁ : Continuous (fun p : I × ℝ => f p.1.val) := hf.domRestrict.comp continuous_fst
    have h₂ : Continuous (fun p : I × ℝ => g p.1.val) := hg.domRestrict.comp continuous_fst
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_subtype_val.comp continuous_fst
    · apply continuous_back.comp
      apply Continuous.subtype_mk
      exact h₁.add ((h₂.sub h₁).mul (continuous_height.comp continuous_snd))
  continuous_invFun := by
    have h₀ : Continuous (fun q : band I f g => q.val.1) := continuous_subtype_val.fst
    have h₁ : Continuous (fun q : band I f g => f q.val.1) :=
      hf.comp_continuous h₀ (fun q => q.property.1)
    have h₂ : Continuous (fun q : band I f g => g q.val.1) :=
      hg.comp_continuous h₀ (fun q => q.property.1)
    apply Continuous.prodMk
    · exact h₀.subtype_mk _
    · apply continuous_back.comp
      apply Continuous.subtype_mk
      exact ((continuous_height.comp continuous_subtype_val.snd).sub h₁).div
        (h₂.sub h₁) (fun q => sub_ne_zero.mpr (h _ q.property.1).ne')

end NonlinearBKNMorphism.Subexamples.MultiSection.Vertical
