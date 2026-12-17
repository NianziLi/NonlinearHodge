import ComplexFiberBundle.Geometry.FlatBundles.PuncturedLineTransport
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy.Cuts

set_option maxHeartbeats 2700000

open unitInterval
open scoped Topology Classical

/- The fundamental group of the plane with 1, 2 and 3 removed.
The signed height and real coordinate identify either open set with a
half plane. Interpolation there supplies paths and relative homotopies.
The resulting three loop classes generate, and transport realizes arbitrary
images of the generators. -/

def rect (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

theorem rect_re (x y : ℝ) : (rect x y).re = x := by simp [rect]
theorem rect_im (x y : ℝ) : (rect x y).im = y := by simp [rect]
theorem rect_parts (z : ℂ) : rect z.re z.im = z :=
  Complex.ext (rect_re _ _) (rect_im _ _)

theorem orient_twice (i : Bool) (x : ℝ) : orient i (orient i x) = x := by
  cases i <;> simp [orient]

def arc (i : Bool) (t : I) (z w : ℂ) : ℂ :=
  let r := mix t z.re w.re
  rect r (orient i (mix t (height i z) (height i w) - gap r))

theorem restore (i : Bool) (z : ℂ) :
    rect z.re (orient i (height i z - gap z.re)) = z := by
  have e : height i z - gap z.re = orient i z.im := by
    unfold height
    ring
  rw [e, orient_twice, rect_parts]

theorem arc_zero (i : Bool) (z w : ℂ) : arc i 0 z w = z := by
  simpa only [arc, mix_zero] using restore i z

theorem arc_one (i : Bool) (z w : ℂ) : arc i 1 z w = w := by
  simpa only [arc, mix_one] using restore i w

theorem arc_self (i : Bool) (t : I) (z : ℂ) : arc i t z z = z := by
  simpa only [arc, mix_self] using restore i z

theorem arc_height (i : Bool) (t : I) (z w : ℂ) :
    height i (arc i t z w) = mix t (height i z) (height i w) := by
  conv_lhs =>
    unfold height
    unfold arc
  simp only [rect_re, rect_im, orient_twice]
  ring

theorem arc_cont {Y : Type*} [TopologicalSpace Y]
    (i : Bool) {t : Y → I} {z w : Y → ℂ}
    (ht : Continuous t) (hz : Continuous z) (hw : Continuous w) :
    Continuous (fun u => arc i (t u) (z u) (w u)) := by
  have hr := mix_cont ht (Complex.continuous_re.comp hz) (Complex.continuous_re.comp hw)
  have hh := mix_cont ht ((height_cont i).comp hz) ((height_cont i).comp hw)
  have hi := (orient_cont i).comp (hh.sub (gap_cont.comp hr))
  exact (Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul
      (show Continuous (fun _ : Y => Complex.I) from continuous_const))

def arcPoint (i : Bool) (t : I) (x y : S) (hx : side i x) (hy : side i y) : S :=
  ⟨arc i t x.val y.val, safe_point i _ (by
    rw [arc_height]
    exact mix_pos t hx hy)⟩

def link (i : Bool) {x y : S} (hx : side i x) (hy : side i y) : Path x y where
  toFun t := arcPoint i t x y hx hy
  continuous_toFun := by
    unfold arcPoint
    apply Continuous.subtype_mk
    exact arc_cont i continuous_id continuous_const continuous_const
  source' := Subtype.ext (arc_zero i _ _)
  target' := Subtype.ext (arc_one i _ _)

theorem pathConnected_puncturedLine : PathConnectedSpace PuncturedLine := by
  refine ⟨⟨basepoint⟩, ?_⟩
  intro x y
  obtain ⟨i, hi⟩ := cover x
  obtain ⟨j, hj⟩ := cover y
  exact ⟨(link i hi (base_side i)).trans (link j (base_side j) hj)⟩

theorem link_inside (i : Bool) {x y : S} (hx : side i x) (hy : side i y) (t : I) :
    side i (link i hx hy t) := by
  change 0 < height i (arc i t x.val y.val)
  rw [arc_height]
  exact mix_pos t hx hy

theorem build_homotopy {x y : S} {p q : Path x y}
    (F : I × I → S) (hc : Continuous F)
    (h₀ : ∀ t, F (0, t) = p t) (h₁ : ∀ t, F (1, t) = q t)
    (hs : ∀ u, F (u, 0) = x) (ht : ∀ u, F (u, 1) = y) : p.Homotopic q := by
  refine ⟨{
    toFun := F
    continuous_toFun := hc
    map_zero_left := h₀
    map_one_left := h₁
    prop' := ?_ }⟩
  intro u v hv
  change F (u, v) = p v
  have hv' : v = 0 ∨ v = 1 := by simpa using hv
  rcases hv' with h | h
  · rw [h, hs, p.source]
  · rw [h, ht, p.target]

theorem sheet_homotopic {x y : S} (i : Bool) (p q : Path x y)
    (hp : ∀ t, side i (p t)) (hq : ∀ t, side i (q t)) : p.Homotopic q := by
  refine build_homotopy
    (fun u => arcPoint i u.1 (p u.2) (q u.2) (hp u.2) (hq u.2)) ?_ ?_ ?_ ?_ ?_
  · unfold arcPoint
    apply Continuous.subtype_mk
    exact arc_cont i continuous_fst
      (continuous_subtype_val.comp (p.continuous.comp continuous_snd))
      (continuous_subtype_val.comp (q.continuous.comp continuous_snd))
  · intro t
    exact Subtype.ext (arc_zero i _ _)
  · intro t
    exact Subtype.ext (arc_one i _ _)
  · intro u
    apply Subtype.ext
    change arc i u (p 0).val (q 0).val = x.val
    rw [p.source, q.source, arc_self]
  · intro u
    apply Subtype.ext
    change arc i u (p 1).val (q 1).val = y.val
    rw [p.target, q.target, arc_self]

theorem trans_inside {x y z : S} {i : Bool} {p : Path x y} {q : Path y z}
    (hp : ∀ t, side i (p t)) (hq : ∀ t, side i (q t)) (t : I) :
    side i ((p.trans q) t) := by
  rw [Path.trans_apply]
  split
  · apply hp
  · apply hq

/-- Two points lie between the same consecutive cuts. -/
def Together (x y : S) : Prop :=
  (x.val.re < 1 ↔ y.val.re < 1) ∧ (x.val.re < 2 ↔ y.val.re < 2) ∧
    (x.val.re < 3 ↔ y.val.re < 3)

theorem mix_abs (t : I) (r s k : ℝ) (h : r < k ↔ s < k) :
    |mix t r s - k| = mix t |r - k| |s - k| := by
  have he : mix t r s - k = mix t (r - k) (s - k) := by
    unfold mix
    ring
  rw [he]
  by_cases hr : r < k
  · have hs := h.mp hr
    have hr' := sub_nonpos.mpr hr.le
    have hs' := sub_nonpos.mpr hs.le
    have hm : mix t (r - k) (s - k) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) hr')
        (mul_nonpos_of_nonneg_of_nonpos t.property.1 hs')
    rw [abs_of_nonpos hm, abs_of_nonpos hr', abs_of_nonpos hs']
    unfold mix
    ring
  · have hs : ¬ s < k := fun e => hr (h.mpr e)
    have hr' := sub_nonneg.mpr (le_of_not_gt hr)
    have hs' := sub_nonneg.mpr (le_of_not_gt hs)
    have hm : 0 ≤ mix t (r - k) (s - k) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hr')
        (mul_nonneg t.property.1 hs')
    rw [abs_of_nonneg hm, abs_of_nonneg hr', abs_of_nonneg hs']

theorem height_pos_iff (i : Bool) (z : ℂ) :
    0 < height i z ↔
      0 < |z.re - 1| + orient i z.im ∧ 0 < |z.re - 2| + orient i z.im ∧
      0 < |z.re - 3| + orient i z.im := by
  unfold height gap
  rw [← sub_lt_iff_lt_add, lt_min_iff, lt_min_iff]
  simp only [sub_lt_iff_lt_add]

def straight (t : I) (z w : ℂ) : ℂ :=
  rect (mix t z.re w.re) (mix t z.im w.im)

theorem straight_pos {x y : S} (i : Bool) (t : I)
    (hx : side i x) (hy : side i y) (h : Together x y) :
    0 < height i (straight t x.val y.val) := by
  have hx' := (height_pos_iff i x.val).mp hx
  have hy' := (height_pos_iff i y.val).mp hy
  have aux (k : ℝ) (hk : x.val.re < k ↔ y.val.re < k)
      (h₁ : 0 < |x.val.re - k| + orient i x.val.im)
      (h₂ : 0 < |y.val.re - k| + orient i y.val.im) :
      0 < |mix t x.val.re y.val.re - k| + orient i (mix t x.val.im y.val.im) := by
    rw [mix_abs t _ _ _ hk]
    have e : mix t |x.val.re - k| |y.val.re - k| +
        orient i (mix t x.val.im y.val.im) =
        mix t (|x.val.re - k| + orient i x.val.im)
          (|y.val.re - k| + orient i y.val.im) := by
      cases i <;> simp [orient, mix] <;> ring
    rw [e]
    exact mix_pos t h₁ h₂
  apply (height_pos_iff _ _).mpr
  simp only [straight, rect_re, rect_im]
  exact ⟨aux 1 h.1 hx'.1 hy'.1, aux 2 h.2.1 hx'.2.1 hy'.2.1,
    aux 3 h.2.2 hx'.2.2 hy'.2.2⟩

def slide {x y : S} (hx : Both x) (hy : Both y) (h : Together x y) : Path x y where
  toFun t := ⟨straight t x.val y.val, safe_point false _ (straight_pos false t hx.1 hy.1 h)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hr : Continuous (fun t : I => mix t x.val.re y.val.re) :=
      mix_cont continuous_id continuous_const continuous_const
    have hi : Continuous (fun t : I => mix t x.val.im y.val.im) :=
      mix_cont continuous_id continuous_const continuous_const
    exact (Complex.continuous_ofReal.comp hr).add
      ((Complex.continuous_ofReal.comp hi).mul continuous_const)
  source' := by
    apply Subtype.ext
    change straight 0 x.val y.val = x.val
    simp only [straight, mix_zero, rect_parts]
  target' := by
    apply Subtype.ext
    change straight 1 x.val y.val = y.val
    simp only [straight, mix_one, rect_parts]

open CategoryTheory

abbrev Obj (x : S) := FundamentalGroupoid.mk x

def cls {x y : S} (p : Path x y) : Obj x ⟶ Obj y := ⟦p⟧
def wrap (u : Based) : Loops := .of u

theorem cls_hom {x y : S} {p q : Path x y} (h : p.Homotopic q) : cls p = cls q := by
  unfold cls
  exact Quotient.sound h

theorem cls_trans {x y z : S} (p : Path x y) (q : Path y z) :
    cls (p.trans q) = cls p ≫ cls q := rfl

def frame (i : Bool) (x : S) (hx : side i x) : Obj basepoint ⟶ Obj x :=
  cls (link i (base_side i) hx)

theorem frame_base (i : Bool) : frame i basepoint (base_side i) = 𝟙 (Obj basepoint) := by
  change cls (link i (base_side i) (base_side i)) = cls (Path.refl basepoint)
  exact cls_hom (sheet_homotopic i _ _
    (link_inside i (base_side i) (base_side i)) (fun _ => base_side i))

theorem frame_move {x y : S} (i : Bool) (hx : side i x) (hy : side i y)
    (p : Path x y) (hp : ∀ t, side i (p t)) :
    frame i x hx ≫ cls p = frame i y hy := by
  change cls ((link i (base_side i) hx).trans p) = cls (link i (base_side i) hy)
  exact cls_hom (sheet_homotopic i _ _
    (trans_inside (link_inside i (base_side i) hx) hp) (link_inside i (base_side i) hy))

def turn (x : S) (hx : Both x) : Loops :=
  wrap (cls ((link false (base_side false) hx.1).trans
    (link true hx.2 (base_side true))))

theorem turn_triangle (x : S) (hx : Both x) :
    (turn x hx).asHom ≫ frame true x hx.2 = frame false x hx.1 := by
  let p := link true hx.2 (base_side true)
  let q := link true (base_side true) hx.2
  have h : cls p ≫ cls q = 𝟙 (Obj x) := by
    change cls (p.trans q) = cls (Path.refl x)
    apply cls_hom
    apply sheet_homotopic true
    · exact trans_inside (link_inside true hx.2 (base_side true))
        (link_inside true (base_side true) hx.2)
    · exact fun _ => hx.2
  change (frame false x hx.1 ≫ cls p) ≫ cls q = _
  rw [Category.assoc, h, Category.comp_id]

theorem turn_base : turn basepoint base_both = 1 := by
  have h := turn_triangle basepoint base_both
  rw [frame_base true, frame_base false, Category.comp_id] at h
  exact congrArg wrap h

theorem turn_eq {x y : S} (hx : Both x) (hy : Both y) (h : Together x y) :
    turn x hx = turn y hy := by
  let p := slide hx hy h
  have hp₀ (t : I) : side false (p t) := straight_pos false t hx.1 hy.1 h
  have hp₁ (t : I) : side true (p t) := straight_pos true t hx.2 hy.2 h
  have hu := frame_move false hx.1 hy.1 p hp₀
  have hl := frame_move true hx.2 hy.2 p hp₁
  have he : (turn x hx).asHom = (turn y hy).asHom := by
    apply (cancel_mono (frame true y hy.2)).mp
    rw [turn_triangle y hy, ← hu, ← hl, ← Category.assoc, turn_triangle x hx]
  exact congrArg wrap he

/-- Cross from the upper sheet to the lower sheet in each non-base
component of the overlap, returning along the lower sheet. -/
def letter : Fin 3 → Loops
  | 0 => turn middle middle_both
  | 1 => turn rightMiddle rightMiddle_both
  | 2 => turn outside outside_both

theorem turn_code (x : S) (h : Both x) : turn x h = label letter x := by
  unfold label
  split
  · rename_i h₁
    refine (turn_eq h base_both ?_).trans turn_base
    exact ⟨iff_of_true h₁ (by norm_num [basepoint]),
      iff_of_true (by linarith) (by norm_num [basepoint]),
      iff_of_true (by linarith) (by norm_num [basepoint])⟩
  · rename_i h₁
    split
    · rename_i h₂
      exact turn_eq h middle_both
        ⟨iff_of_false h₁ (by norm_num [middle]), iff_of_true h₂ (by norm_num [middle]),
          iff_of_true (by linarith) (by norm_num [middle])⟩
    · rename_i h₂
      split
      · rename_i h₃
        exact turn_eq h rightMiddle_both
          ⟨iff_of_false h₁ (by norm_num [rightMiddle]),
            iff_of_false h₂ (by norm_num [rightMiddle]),
            iff_of_true h₃ (by norm_num [rightMiddle])⟩
      · rename_i h₃
        exact turn_eq h outside_both
          ⟨iff_of_false h₁ (by norm_num [outside]), iff_of_false h₂ (by norm_num [outside]),
            iff_of_false h₃ (by norm_num [outside])⟩

theorem realize_turn {G : Type*} [Group G] (L : Fin 3 → G) (x : S) (h : Both x) :
    realize L (turn x h) = label L x := by
  change run L ((link false (base_side false) h.1).trans
    (link true h.2 (base_side true))) = _
  rw [run_trans,
    run_sheet L (link true h.2 (base_side true)) true
      (link_inside true h.2 (base_side true)),
    run_sheet L (link false (base_side false) h.1) false
      (link_inside false (base_side false) h.1)]
  simp [delta, weight, label_base]

theorem realize_letter {G : Type*} [Group G] (L : Fin 3 → G) (i : Fin 3) :
    realize L (letter i) = L i := by
  fin_cases i
  · exact (realize_turn L middle middle_both).trans (by norm_num [label, middle])
  · exact (realize_turn L rightMiddle rightMiddle_both).trans (by norm_num [label, rightMiddle])
  · exact (realize_turn L outside outside_both).trans (by norm_num [label, outside])

theorem other_side (x : S) (h : ¬ side false x) : side true x := by
  obtain ⟨i, hi⟩ := cover x
  cases i
  · exact (h hi).elim
  · exact hi

def reference (x : S) : Obj basepoint ⟶ Obj x :=
  if h : side false x then frame false x h
  else (label letter x).asHom ≫ frame true x (other_side x h)

theorem reference_frame (i : Bool) (x : S) (hx : side i x) :
    reference x = (weight letter i x).asHom ≫ frame i x hx := by
  cases i
  · unfold reference
    rw [dite_eq_left hx]
    change frame false x hx = 𝟙 (Obj basepoint) ≫ frame false x hx
    rw [Category.id_comp]
  · change reference x = (label letter x).asHom ≫ frame true x hx
    unfold reference
    split
    · rename_i h
      rw [← turn_code x ⟨h, hx⟩]
      exact (turn_triangle x ⟨h, hx⟩).symm
    · rfl

theorem reference_base : reference basepoint = 𝟙 (Obj basepoint) := by
  unfold reference
  rw [dite_eq_left (base_side false), frame_base]

theorem reference_move {x y : S} (i : Bool) (hx : side i x) (hy : side i y)
    (p : Path x y) (hp : ∀ t, side i (p t)) :
    reference x ≫ cls p = (delta letter i x y).asHom ≫ reference y := by
  rw [reference_frame i x hx, reference_frame i y hy, Category.assoc,
    frame_move i hx hy p hp, ← Category.assoc]
  change (weight letter i x).asHom ≫ frame i y hy =
    (weight letter i y * delta letter i x y).asHom ≫ frame i y hy
  rw [delta, mul_inv_cancel_left]

/-- A path in the time interval used to restrict a path to a subinterval. -/
def timePath (s t : I) : Path s t where
  toFun u := mid u s t
  continuous_toFun := mid_cont continuous_id continuous_const continuous_const
  source' := mid_zero s t
  target' := mid_one s t

def portion {x y : S} (p : Path x y) (s t : I) : Path (p s) (p t) :=
  (timePath s t).map p.continuous

theorem portion_trans {x y : S} (p : Path x y) (s m t : I) :
    cls (portion p s m) ≫ cls (portion p m t) = cls (portion p s t) := by
  let f := (timePath s m).trans (timePath m t)
  let g := timePath s t
  have he (u : I) : p (f u) = ((portion p s m).trans (portion p m t)) u := by
    unfold f
    rw [Path.trans_apply, Path.trans_apply]
    split <;> rfl
  rw [← cls_trans]
  apply cls_hom
  refine build_homotopy (fun a => p (mid a.1 (f a.2) (g a.2))) ?_ ?_ ?_ ?_ ?_
  · exact p.continuous.comp (mid_cont continuous_fst
      (f.continuous.comp continuous_snd) (g.continuous.comp continuous_snd))
  · intro u
    change p (mid 0 (f u) (g u)) = _
    rw [mid_zero, he]
  · intro u
    change p (mid 1 (f u) (g u)) = p (g u)
    rw [mid_one]
  · intro u
    change p (mid u (f 0) (g 0)) = p s
    rw [f.source, g.source, mid_self]
  · intro u
    change p (mid u (f 1) (g 1)) = p t
    rw [f.target, g.target, mid_self]

theorem travel_class {x y : S} (p : Path x y) {s t : I} {a : Loops}
    (h : Travel letter p s t a) :
    reference (p s) ≫ cls (portion p s t) = a.asHom ≫ reference (p t) := by
  induction h with
  | @leg s t i hst H =>
    apply reference_move i (H s le_rfl hst) (H t hst le_rfl)
    intro r
    have hr := mid_between r hst
    exact H (mid r s t) hr.1 hr.2
  | @join s m t a b h k ih jh =>
    rw [← portion_trans p s m t, ← Category.assoc, ih,
      Category.assoc, jh, ← Category.assoc]
    rfl

theorem class_congr {x y u v : S} (p : Path x y) (q : Path u v) (a : Loops)
    (he : ∀ t, p t = q t)
    (hp : reference x ≫ cls p = a.asHom ≫ reference y) :
    reference u ≫ cls q = a.asHom ≫ reference v := by
  have h₀ : x = u := p.source.symm.trans ((he 0).trans q.source)
  have h₁ : y = v := p.target.symm.trans ((he 1).trans q.target)
  subst u
  subst v
  have e : p = q := by
    ext t
    rw [he t]
  rw [← e]
  exact hp

theorem run_loop (p : Path basepoint basepoint) : run letter p = wrap (cls p) := by
  have h : reference basepoint ≫ cls p =
      (run letter p).asHom ≫ reference basepoint := by
    refine class_congr (portion p 0 1) p (run letter p) ?_
      (travel_class p (run_spec letter p))
    intro t
    change p (mid t 0 1) = p t
    rw [mid_unit]
  rw [reference_base, Category.id_comp, Category.comp_id] at h
  exact congrArg wrap h.symm

theorem letter_generates : Generates letter := by
  intro K hK γ
  have hw (i : Bool) (x : S) : weight letter i x ∈ K := by
    unfold weight
    split
    · unfold label
      split
      · exact K.one_mem
      · split
        · exact hK _
        · split <;> exact hK _
    · exact K.one_mem
  have ht {f : I → S} {s t : I} {w : Loops}
      (p : Travel letter f s t w) : w ∈ K := by
    induction p with
    | @leg s t i _ _ => exact K.mul_mem (K.inv_mem (hw i (f t))) (hw i (f s))
    | join _ _ ih jh => exact K.mul_mem jh ih
  have hm (u : Based) : wrap u ∈ K := by
    refine Quotient.inductionOn u ?_
    intro p
    change wrap (cls p) ∈ K
    rw [← run_loop p]
    exact ht (run_spec letter p)
  exact hm γ.asHom

theorem hom_ext {H : Type*} [Group H] {s : Fin 3 → Loops} (hs : Generates s)
    {f g : Loops →* H} (h : ∀ i, f (s i) = g (s i)) : f = g := by
  let K : Subgroup Loops :=
    { carrier := {x | f x = g x}
      one_mem' := (map_one f).trans (map_one g).symm
      mul_mem' := by
        intro x y hx hy
        change f x = g x at hx
        change f y = g y at hy
        change f (x * y) = g (x * y)
        rw [map_mul, map_mul, hx, hy]
      inv_mem' := by
        intro x hx
        change f x = g x at hx
        change f x⁻¹ = g x⁻¹
        rw [map_inv, map_inv, hx] }
  exact DFunLike.ext f g fun x => hs K h x

/- Finite permutation representations separate loop classes. This proves
that a surjective endomorphism is injective and allows us to use any
ordered generating triple in the statement of the example. -/
private def FiniteTrace (g : Loops) : Prop :=
  ∀ z : Loops, ∃ s : Finset Loops,
    ∀ (D : Type) (m : Loops → D) (p : Loops →* Equiv.Perm D),
      (∀ i x, x ∈ s → p (letter i) (m x) = m (letter i * x)) →
      p g (m z) = m (g * z)

private theorem finite_trace (g : Loops) : FiniteTrace g := by
  have hone : FiniteTrace 1 := by
    intro z
    refine ⟨∅, ?_⟩
    intro D m p hp
    rw [map_one, one_mul]
    rfl
  have hmul {u v : Loops} (hu : FiniteTrace u) (hv : FiniteTrace v) : FiniteTrace (u * v) := by
    intro z
    obtain ⟨s, hs⟩ := hu (v * z)
    obtain ⟨t, ht⟩ := hv z
    refine ⟨s ∪ t, ?_⟩
    intro D m p hp
    have es := hs D m p (fun i x hx => hp i x (Finset.mem_union.mpr (Or.inl hx)))
    have et := ht D m p (fun i x hx => hp i x (Finset.mem_union.mpr (Or.inr hx)))
    rw [map_mul]
    change p u (p v (m z)) = m ((u * v) * z)
    rw [et, es, mul_assoc]
  have hinv {u : Loops} (hu : FiniteTrace u) : FiniteTrace u⁻¹ := by
    intro z
    obtain ⟨s, hs⟩ := hu (u⁻¹ * z)
    refine ⟨s, ?_⟩
    intro D m p hp
    have e := hs D m p hp
    rw [mul_inv_cancel_left] at e
    apply (p u).injective
    rw [map_inv, e]
    exact (p u).apply_symm_apply _
  let K : Subgroup Loops :=
    { carrier := {x | FiniteTrace x}
      one_mem' := hone
      mul_mem' := fun hx hy => hmul hx hy
      inv_mem' := fun hx => hinv hx }
  have hl (i : Fin 3) : FiniteTrace (letter i) := by
    intro z
    refine ⟨{z}, ?_⟩
    intro D m p hp
    exact hp i z (by simp)
  exact letter_generates K hl g

private def toggle (s : Finset Loops) (g : Loops) : (↥s ⊕ ↥s) → (↥s ⊕ ↥s)
  | .inl x => if h : g * x.val ∈ s then .inr ⟨g * x.val, h⟩ else .inl x
  | .inr y => if h : g⁻¹ * y.val ∈ s then .inl ⟨g⁻¹ * y.val, h⟩ else .inr y

private theorem toggle_twice (s : Finset Loops) (g : Loops) :
    Function.Involutive (toggle s g) := by
  rintro (x | y)
  · by_cases hx : g * x.val ∈ s
    · have hy : g⁻¹ * (g * x.val) ∈ s := by
        rw [inv_mul_cancel_left]
        exact x.property
      simp only [toggle, dite_eq_left hx, dite_eq_left hy]
      exact congrArg Sum.inl (Subtype.ext (inv_mul_cancel_left _ _))
    · simp only [toggle, dite_eq_right hx]
  · by_cases hy : g⁻¹ * y.val ∈ s
    · have hx : g * (g⁻¹ * y.val) ∈ s := by
        rw [mul_inv_cancel_left]
        exact y.property
      simp only [toggle, dite_eq_left hy, dite_eq_left hx]
      exact congrArg Sum.inr (Subtype.ext (mul_inv_cancel_left _ _))
    · simp only [toggle, dite_eq_right hy]

private def stepPerm (s : Finset Loops) (g : Loops) : Equiv.Perm (↥s ⊕ ↥s) :=
  let e : Equiv.Perm (↥s ⊕ ↥s) :=
    { toFun := toggle s g
      invFun := toggle s g
      left_inv := toggle_twice s g
      right_inv := toggle_twice s g }
  e.trans (Equiv.sumComm _ _)

private theorem stepPerm_apply (s : Finset Loops) (g z : Loops)
    (hz : z ∈ s) (hg : g * z ∈ s) :
    stepPerm s g (Sum.inl (⟨z, hz⟩ : ↥s)) = Sum.inl (⟨g * z, hg⟩ : ↥s) := by
  change Equiv.sumComm (↥s) (↥s) (toggle s g (.inl ⟨z, hz⟩)) = _
  rw [toggle, dite_eq_left hg]
  rfl

private theorem finite_kernel {D : Type} [Finite D]
    (f : Loops →* Loops) (hf : Function.Surjective f)
    (p : Loops →* Equiv.Perm D) {x : Loops} (hx : f x = 1) : p x = 1 := by
  let : Fintype D := Fintype.ofFinite D
  let ev : (Loops →* Equiv.Perm D) → Fin 3 → D → D := fun q i z => q (letter i) z
  have hev : Function.Injective ev := by
    intro q r h
    apply hom_ext letter_generates
    intro i
    apply Equiv.ext
    intro z
    exact congrFun (congrFun h i) z
  let : Finite (Loops →* Equiv.Perm D) := Finite.of_injective ev hev
  let pre : (Loops →* Equiv.Perm D) → (Loops →* Equiv.Perm D) := fun q => q.comp f
  have hi : Function.Injective pre := by
    intro q r e
    apply DFunLike.ext _ _
    intro z
    obtain ⟨y, rfl⟩ := hf z
    exact DFunLike.congr_fun e y
  obtain ⟨q, hq⟩ := (Finite.surjective_of_injective hi) p
  change q.comp f = p at hq
  rw [← hq]
  change q (f x) = 1
  rw [hx, map_one]

private theorem kernel_trivial (f : Loops →* Loops) (hf : Function.Surjective f)
    (g : Loops) (hg : f g = 1) : g = 1 := by
  obtain ⟨s, hs⟩ := finite_trace g 1
  let U : Finset Loops := insert 1 (insert g
    (s ∪ Finset.univ.biUnion (fun i : Fin 3 => s.image (fun z => letter i * z))))
  have h1 : (1 : Loops) ∈ U := by simp [U]
  have hG : g ∈ U := by simp [U]
  have hin (z : Loops) (hz : z ∈ s) : z ∈ U := by
    simp only [U, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inl hz))
  have hnext (i : Fin 3) (z : Loops) (hz : z ∈ s) : letter i * z ∈ U := by
    simp only [U, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inr (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩)))
  let mark (z : Loops) : ↥U ⊕ ↥U :=
    if h : z ∈ U then .inl ⟨z, h⟩ else .inl ⟨1, h1⟩
  have hmark {z : Loops} (hz : z ∈ U) : mark z = Sum.inl (⟨z, hz⟩ : ↥U) := by
    simp only [mark, dite_eq_left hz]
  let stepImages : Fin 3 → Equiv.Perm (↥U ⊕ ↥U) := fun i => stepPerm U (letter i)
  let p := realize stepImages
  have hstep (i : Fin 3) (z : Loops) (hz : z ∈ s) :
      p (letter i) (mark z) = mark (letter i * z) := by
    have e : p (letter i) = stepPerm U (letter i) := realize_letter stepImages i
    rw [e, hmark (hin z hz), hmark (hnext i z hz)]
    exact stepPerm_apply U (letter i) z (hin z hz) (hnext i z hz)
  have he := hs (↥U ⊕ ↥U) mark p hstep
  rw [finite_kernel f hf p hg, mul_one] at he
  change mark 1 = mark g at he
  rw [hmark h1, hmark hG] at he
  exact (congrArg (fun x : ↥U => x.val) (Sum.inl.inj he)).symm

theorem injective_of_surjective (f : Loops →* Loops) (hf : Function.Surjective f) :
    Function.Injective f := by
  intro x y h
  have hk : f (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have e := kernel_trivial f hf _ hk
  calc
    x = x * y⁻¹ * y := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = y := by rw [e, one_mul]

theorem realize_surjective (s : Fin 3 → Loops) (hs : Generates s) :
    Function.Surjective (realize s) := by
  let f := realize s
  let K : Subgroup Loops :=
    { carrier := Set.range f
      one_mem' := ⟨1, map_one f⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, map_mul f x y⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x⁻¹, map_inv f x⟩ }
  intro γ
  exact hs K (fun i => ⟨letter i, realize_letter s i⟩) γ

def rebase (s : Fin 3 → Loops) (hs : Generates s) : Loops ≃* Loops :=
  MulEquiv.ofBijective (realize s)
    ⟨injective_of_surjective _ (realize_surjective s hs), realize_surjective s hs⟩

theorem rebase_letter (s : Fin 3 → Loops) (hs : Generates s) (i : Fin 3) :
    rebase s hs (letter i) = s i := realize_letter s i

/-- Extend any prescribed triple of values on a generating triple. -/
def liftImages (s : Fin 3 → Loops) (hs : Generates s) {G : Type*} [Group G]
    (L : Fin 3 → G) : Loops →* G :=
  (realize L).comp (rebase s hs).symm.toMonoidHom

theorem liftImages_apply (s : Fin 3 → Loops) (hs : Generates s) {G : Type*} [Group G]
    (L : Fin 3 → G) (i : Fin 3) : liftImages s hs L (s i) = L i := by
  change realize L ((rebase s hs).symm (s i)) = L i
  rw [← rebase_letter s hs i, MulEquiv.symm_apply_apply, realize_letter]

theorem free_generators (s : Fin 3 → Loops) (hs : Generates s) {G : Type*} [Group G]
    (L : Fin 3 → G) : ∃! f : Loops →* G, ∀ i, f (s i) = L i := by
  refine ⟨liftImages s hs L, liftImages_apply s hs L, ?_⟩
  intro f hf
  exact hom_ext hs fun i => (hf i).trans (liftImages_apply s hs L i).symm

/-- Each generating triple is a free basis. The map out of the abstract
free group sends its three canonical generators to the given loop classes. -/
def freeEquiv (s : Fin 3 → Loops) (hs : Generates s) : FreeGroup (Fin 3) ≃* Loops where
  toFun := FreeGroup.lift s
  invFun := liftImages s hs FreeGroup.of
  left_inv x := by
    have h : (liftImages s hs FreeGroup.of).comp (FreeGroup.lift s) =
        MonoidHom.id (FreeGroup (Fin 3)) := by
      apply FreeGroup.ext_hom
      intro i
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, liftImages_apply, MonoidHom.id_apply]
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h : (FreeGroup.lift s).comp (liftImages s hs FreeGroup.of) =
        MonoidHom.id Loops := by
      apply hom_ext hs
      intro i
      rw [MonoidHom.comp_apply, liftImages_apply, FreeGroup.lift_apply_of, MonoidHom.id_apply]
    exact DFunLike.congr_fun h x
  map_mul' := map_mul (FreeGroup.lift s)

theorem freeEquiv_of (s : Fin 3 → Loops) (hs : Generates s) (i : Fin 3) :
    freeEquiv s hs (FreeGroup.of i) = s i := FreeGroup.lift_apply_of

theorem exists_free_generators :
    ∃ s : Fin 3 → Loops, Generates s ∧
      ∃ e : FreeGroup (Fin 3) ≃* Loops, ∀ i, e (FreeGroup.of i) = s i :=
  ⟨letter, letter_generates, freeEquiv letter letter_generates,
    freeEquiv_of letter letter_generates⟩

end ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy.Cuts

end
