import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.CompactOpen
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Li and Sheng, arXiv:2602.13838v3, proof of Lemma 3.23, line 1455.

We use double mapping cylinders. The two halves of each oriented edge
meet at its midpoint. The disk is the cone on the resulting one-edge
circle. The two open sets in the cylinder calculation omit the two
opposite ends. Their radial contractions give the change of basepoint.

The van Kampen calculation below is proved by gluing group-valued
transports on continuous paths. The fundamental group itself uses the
homotopy classes of paths in Mathlib's topological fundamental groupoid.
Multiplication follows traversal order.
-/

namespace NzLean.HolomorphicConnections.PolygonEdgePresentation

noncomputable section

open Set Filter
open scoped Topology ContinuousMap unitInterval

variable {X Y G K : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Group G] [Group K]

private theorem bottomI (t : I) : (0 : I) ≤ t := t.2.1
private theorem topI (t : I) : t ≤ (1 : I) := t.2.2

private theorem valZero : ((0 : I) : ℝ) = 0 := rfl
private theorem valOne : ((1 : I) : ℝ) = 1 := rfl

private theorem endsNe : (0 : I) ≠ 1 := by
  intro h
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val h)

def half : I := ⟨1 / 2, by constructor <;> linarith⟩

private theorem valHalf : (half : ℝ) = 1 / 2 := rfl
private theorem halfPos : (0 : I) < half := by
  change (0 : ℝ) < 1 / 2
  linarith
private theorem halfLt : half < (1 : I) := by
  change (1 : ℝ) / 2 < 1
  linarith

def blend (a b : I) : C(I, I) := by
  refine ⟨fun t => ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), ?_⟩, ?_⟩
  · constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) a.2.1)
        (mul_nonneg t.2.1 b.2.1)
    · calc
        _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left a.2.2 (sub_nonneg.mpr t.2.2))
            (mul_le_mul_of_nonneg_left b.2.2 t.2.1)
        _ = 1 := by ring
  · fun_prop

private theorem blendVal (a b t : I) :
    (blend a b t : ℝ) = (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) := rfl

private theorem blendCont {a b t : Y → I} (ha : Continuous a) (hb : Continuous b)
    (ht : Continuous t) : Continuous (fun y => blend (a y) (b y) (t y)) := by
  exact Continuous.subtype_mk
    (show Continuous (fun y => (1 - (t y : ℝ)) * (a y : ℝ) +
      (t y : ℝ) * (b y : ℝ)) by fun_prop)
    (fun y => (blend (a y) (b y) (t y)).2)

@[simp] theorem blendStart (a b : I) : blend a b 0 = a := by
  apply Subtype.ext
  rw [blendVal, valZero]
  ring

@[simp] theorem blendEnd (a b : I) : blend a b 1 = b := by
  apply Subtype.ext
  rw [blendVal, valOne]
  ring

@[simp] theorem blendSame (a t : I) : blend a a t = a := by
  apply Subtype.ext
  rw [blendVal]
  ring

private theorem blendFull (t : I) : blend 0 1 t = t := by
  apply Subtype.ext
  rw [blendVal, valZero, valOne]
  ring

private theorem blendBetween {a b : I} (hab : a ≤ b) (t : I) :
    a ≤ blend a b t ∧ blend a b t ≤ b := by
  have h : (a : ℝ) ≤ (b : ℝ) := hab
  have h₀ := mul_nonneg t.2.1 (sub_nonneg.mpr h)
  have h₁ := mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h)
  change (a : ℝ) ≤ (blend a b t : ℝ) ∧ (blend a b t : ℝ) ≤ (b : ℝ)
  rw [blendVal]
  constructor <;> nlinarith

def seg (p : C(I, X)) (a b : I) : C(I, X) := p.comp (blend a b)

@[simp] theorem segStart (p : C(I, X)) (a b : I) : seg p a b 0 = p a := by
  change p (blend a b 0) = p a
  rw [blendStart]

@[simp] theorem segEnd (p : C(I, X)) (a b : I) : seg p a b 1 = p b := by
  change p (blend a b 1) = p b
  rw [blendEnd]

@[simp] theorem segSame (p : C(I, X)) (a : I) :
    seg p a a = ContinuousMap.const I (p a) := by
  apply ContinuousMap.ext
  intro t
  change p (blend a a t) = p a
  rw [blendSame]

@[simp] theorem segFull (p : C(I, X)) : seg p 0 1 = p := by
  apply ContinuousMap.ext
  intro t
  change p (blend 0 1 t) = p t
  rw [blendFull]

def row (h : C(I × I, X)) (y : I) : C(I, X) :=
  ⟨fun x => h (x, y), by fun_prop⟩

def col (h : C(I × I, X)) (x : I) : C(I, X) :=
  ⟨fun y => h (x, y), by fun_prop⟩

/-- Transport along paths, with the boundary identity for every continuous square. -/
structure Flat (X G : Type) [TopologicalSpace X] [Group G] where
  run : C(I, X) → G
  fixed : ∀ x, run (ContinuousMap.const I x) = 1
  square : ∀ h : C(I × I, X),
    run (row h 0) * run (col h 1) = run (col h 0) * run (row h 1)

def Flat.pull (T : Flat X G) (f : C(Y, X)) : Flat Y G where
  run p := T.run (f.comp p)
  fixed x := T.fixed (f x)
  square h := T.square (f.comp h)

def Flat.push (T : Flat X G) (f : G →* K) : Flat X K where
  run p := f (T.run p)
  fixed x := by rw [T.fixed, map_one]
  square h := by rw [← map_mul, ← map_mul, T.square]

def trivialFlat (X G : Type) [TopologicalSpace X] [Group G] : Flat X G where
  run _ := 1
  fixed _ := rfl
  square _ := rfl

private theorem cancelMiddle (a b c u v : G) :
    (a * u * b⁻¹) * (b * v * c⁻¹) = a * (u * v) * c⁻¹ := by group

def Flat.adjust (T : Flat X G) (k : X → G) : Flat X G where
  run p := k (p 0) * T.run p * (k (p 1))⁻¹
  fixed x := by
    change k x * T.run (ContinuousMap.const I x) * (k x)⁻¹ = 1
    rw [T.fixed]
    group
  square h := by
    change (k (h (0, 0)) * T.run (row h 0) * (k (h (1, 0)))⁻¹) *
      (k (h (1, 0)) * T.run (col h 1) * (k (h (1, 1)))⁻¹) =
      (k (h (0, 0)) * T.run (col h 0) * (k (h (0, 1)))⁻¹) *
      (k (h (0, 1)) * T.run (row h 1) * (k (h (1, 1)))⁻¹)
    rw [cancelMiddle, cancelMiddle, T.square]

def Related (T S : Flat X G) (k : X → G) : Prop :=
  ∀ p : C(I, X), T.run p * k (p 1) = k (p 0) * S.run p

private def corner (p : C(I, X)) (a b c : I) : C(I × I, X) :=
  ⟨fun z => p (blend a (blend b c z.2) z.1),
    p.continuous.comp (blendCont continuous_const
      ((blend b c).continuous.comp continuous_snd) continuous_fst)⟩

private def Box (R : C(I, X) → G) (h : C(I × I, X)) : Prop :=
  R (row h 0) * R (col h 1) = R (col h 0) * R (row h 1)

private theorem cutOfBox (R : C(I, X) → G)
    (fixed : ∀ x, R (ContinuousMap.const I x) = 1)
    (p : C(I, X)) (a b c : I) (h : Box R (corner p a b c)) :
    R (seg p a b) * R (seg p b c) = R (seg p a c) := by
  have e₀ : row (corner p a b c) 0 = seg p a b := by
    apply ContinuousMap.ext
    intro t
    change p (blend a (blend b c 0) t) = p (blend a b t)
    rw [blendStart]
  have e₁ : row (corner p a b c) 1 = seg p a c := by
    apply ContinuousMap.ext
    intro t
    change p (blend a (blend b c 1) t) = p (blend a c t)
    rw [blendEnd]
  have f₀ : col (corner p a b c) 0 = ContinuousMap.const I (p a) := by
    apply ContinuousMap.ext
    intro t
    change p (blend a (blend b c t) 0) = p a
    rw [blendStart]
  have f₁ : col (corner p a b c) 1 = seg p b c := by
    apply ContinuousMap.ext
    intro t
    change p (blend a (blend b c t) 1) = p (blend b c t)
    rw [blendEnd]
  unfold Box at h
  rw [e₀, e₁, f₀, f₁, fixed, one_mul] at h
  exact h

theorem Flat.cut (T : Flat X G) (p : C(I, X)) (a b c : I) :
    T.run (seg p a b) * T.run (seg p b c) = T.run (seg p a c) :=
  cutOfBox T.run T.fixed p a b c (T.square _)

private theorem firstHalf {x y z : X} (p : Path x y) (q : Path y z) :
    seg (p.trans q).toContinuousMap 0 half = p.toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  change (p.trans q) (blend 0 half t) = p t
  rw [Path.trans_apply]
  split
  · apply congrArg p
    apply Subtype.ext
    simp only [blendVal, valZero, valHalf]
    ring
  · rename_i h
    simp only [blendVal, valZero, valHalf] at h
    exfalso
    linarith [t.2.2]

private theorem secondHalf {x y z : X} (p : Path x y) (q : Path y z) :
    seg (p.trans q).toContinuousMap half 1 = q.toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  change (p.trans q) (blend half 1 t) = q t
  rw [Path.trans_apply]
  split
  · rename_i h
    have ht : t = 0 := by
      apply Subtype.ext
      simp only [blendVal, valHalf, valOne] at h
      rw [valZero]
      linarith [t.2.1]
    refine Eq.trans ?_ (show y = q t by rw [ht, q.source])
    refine Eq.trans ?_ p.target
    apply congrArg p
    apply Subtype.ext
    simp only [blendVal, valHalf, valOne, ht, valZero]
    ring
  · apply congrArg q
    apply Subtype.ext
    simp only [blendVal, valHalf, valOne]
    ring

theorem Flat.append (T : Flat X G) {x y z : X} (p : Path x y) (q : Path y z) :
    T.run (p.trans q).toContinuousMap = T.run p.toContinuousMap * T.run q.toContinuousMap := by
  have h := T.cut (p.trans q).toContinuousMap 0 half 1
  rw [firstHalf, secondHalf, segFull] at h
  exact h.symm

theorem Flat.reverse (T : Flat X G) {x y : X} (p : Path x y) :
    T.run p.symm.toContinuousMap = (T.run p.toContinuousMap)⁻¹ := by
  have e : seg p.toContinuousMap 1 0 = p.symm.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    change p (blend 1 0 t) = p (unitInterval.symm t)
    apply congrArg p
    apply Subtype.ext
    change (1 - (t : ℝ)) * 1 + (t : ℝ) * 0 = 1 - (t : ℝ)
    ring
  have h := T.cut p.toContinuousMap 0 1 0
  rw [segFull, e, segSame, T.fixed] at h
  calc
    _ = (T.run p.toContinuousMap)⁻¹ *
        (T.run p.toContinuousMap * T.run p.symm.toContinuousMap) := by group
    _ = _ := by rw [h, mul_one]

/-! The open-cover gluing argument. We first prove subdivision on the
interval and on a square, then integrate the local transport along paths. -/

private theorem propagate {P : I → Prop} (h₀ : P 0)
    (h : ∀ x : I, ∃ s ∈ 𝓝 x, ∀ a ∈ s, ∀ b ∈ s, P a → P b) : ∀ x, P x := by
  have ho : IsOpen {x | P x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨s, hs, e⟩ := h x
    exact Filter.mem_of_superset hs (fun y hy => e x (mem_of_mem_nhds hs) y hy hx)
  have hn : IsOpen {x | ¬ P x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨s, hs, e⟩ := h x
    exact Filter.mem_of_superset hs
      (fun y hy hp => hx (e y hy x (mem_of_mem_nhds hs) hp))
  intro x
  by_contra hx
  have bad := isPreconnected_univ _ _ ho hn
    (fun a _ => Classical.em (P a))
    ⟨0, Set.mem_univ _, h₀⟩ ⟨x, Set.mem_univ _, hx⟩
  simp only [Set.univ_inter] at bad
  obtain ⟨y, hy, hny⟩ := bad
  exact hny hy

private theorem thick {x : I} {s : Set I} (hs : s ∈ 𝓝 x) :
    ∃ u ∈ 𝓝 x, ∀ a ∈ u, ∀ b ∈ u, ∀ t : I, a ≤ t → t ≤ b → t ∈ s := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  intro a ha b hb t hat htb
  apply hrs
  have ha' : dist (a : ℝ) (x : ℝ) < r := Metric.mem_ball.mp ha
  have hb' : dist (b : ℝ) (x : ℝ) < r := Metric.mem_ball.mp hb
  have hat' : (a : ℝ) ≤ (t : ℝ) := hat
  have htb' : (t : ℝ) ≤ (b : ℝ) := htb
  apply Metric.mem_ball.mpr
  change dist (t : ℝ) (x : ℝ) < r
  rw [Real.dist_eq, abs_lt] at ha' hb' ⊢
  constructor <;> linarith

private theorem stitch (R : I → I → Prop)
    (paste : ∀ a b c, R a b → R b c → R a c)
    (loc : ∀ x : I, ∃ s ∈ 𝓝 x, ∀ a b : I, a ≤ b →
      (∀ t : I, a ≤ t → t ≤ b → t ∈ s) → R a b) : R 0 1 := by
  have r : R 0 0 := by
    obtain ⟨s, hs, e⟩ := loc 0
    apply e 0 0 le_rfl
    intro t ht ht'
    have et : t = 0 := le_antisymm ht' ht
    subst t
    exact mem_of_mem_nhds hs
  let P (a : I) := ∀ t : I, t ≤ a → R 0 t
  have h₀ : P 0 := by
    intro t ht
    have e := le_antisymm ht (bottomI t)
    subst t
    exact r
  suffices h : P 1 from h 1 le_rfl
  refine propagate (P := P) h₀ ?_ 1
  intro x
  obtain ⟨s, hs, e⟩ := loc x
  obtain ⟨u, hu, d⟩ := thick hs
  refine ⟨u, hu, ?_⟩
  intro a ha b hb h t ht
  rcases le_total t a with hta | hat
  · exact h t hta
  · exact paste 0 a t (h a le_rfl)
      (e a t hat (fun z haz hzt => d a ha b hb z haz (hzt.trans ht)))

private theorem grid (P : I → I → I → I → Prop)
    (horizontal : ∀ a b e c d, P a b c d → P b e c d → P a e c d)
    (vertical : ∀ a b c d e, P a b c d → P a b d e → P a b c e)
    (loc : ∀ x y : I, ∃ u ∈ 𝓝 x, ∃ v ∈ 𝓝 y, ∀ a b c d : I,
      a ≤ b → c ≤ d → (∀ t, a ≤ t → t ≤ b → t ∈ u) →
      (∀ t, c ≤ t → t ≤ d → t ∈ v) → P a b c d) : P 0 1 0 1 := by
  apply stitch (fun a b => P a b 0 1) (fun a b e => horizontal a b e 0 1)
  intro x
  let Q (c d : I) := ∃ u ∈ 𝓝 x, ∀ a b : I, a ≤ b →
    (∀ t, a ≤ t → t ≤ b → t ∈ u) → P a b c d
  change Q 0 1
  apply stitch Q
  · rintro c d e ⟨u, hu, f⟩ ⟨v, hv, g⟩
    refine ⟨u ∩ v, inter_mem hu hv, ?_⟩
    intro a b hab h
    exact vertical a b c d e (f a b hab (fun t ht ht' => (h t ht ht').1))
      (g a b hab (fun t ht ht' => (h t ht ht').2))
  · intro y
    obtain ⟨u, hu, v, hv, e⟩ := loc x y
    refine ⟨v, hv, ?_⟩
    intro c d hcd h
    exact ⟨u, hu, fun a b hab h' => e a b c d hab hcd h' h⟩

private theorem pasteEq {a b c d e f g : G} (h : a * e = d * b)
    (k : c * f = e * g) : (a * c) * f = d * (b * g) := by
  rw [mul_assoc, k, ← mul_assoc, h, mul_assoc]

def Covers (D : Set (Set X)) : Prop := ∀ x : X, ∃ s ∈ D, IsOpen s ∧ x ∈ s

private def PartialRun (D : Set (Set X)) (R : C(I, X) → G)
    (p : C(I, X)) (c : I) (A : I → G) : Prop :=
  A 0 = 1 ∧ ∀ a b : I, a ≤ b → b ≤ c → ∀ s ∈ D,
    (∀ t : I, a ≤ t → t ≤ b → p t ∈ s) → A a * R (seg p a b) = A b

private theorem integrate {D : Set (Set X)} (hc : Covers D)
    (R : C(I, X) → G) (h₀ : ∀ x, R (ContinuousMap.const I x) = 1)
    (hsq : ∀ h : C(I × I, X), ∀ s ∈ D, (∀ t, h t ∈ s) → Box R h)
    (p : C(I, X)) : ∃ A : I → G, PartialRun D R p 1 A := by
  have add (a b c : I) (hab : a ≤ b) (hbc : b ≤ c) (s : Set X) (hs : s ∈ D)
      (h : ∀ t : I, a ≤ t → t ≤ c → p t ∈ s) :
      R (seg p a b) * R (seg p b c) = R (seg p a c) := by
    apply cutOfBox R h₀
    apply hsq _ s hs
    rintro ⟨x, y⟩
    have hy := blendBetween hbc y
    have hx := blendBetween (hab.trans hy.1) x
    exact h _ hx.1 (hx.2.trans hy.2)
  let P (a : I) := ∃ A : I → G, PartialRun D R p a A
  refine propagate (P := P) ?_ ?_ 1
  · refine ⟨fun _ => 1, rfl, ?_⟩
    intro a b hab hb s hs h
    have eb := le_antisymm hb (bottomI b)
    subst b
    have ea := le_antisymm hab (bottomI a)
    subst a
    rw [segSame, h₀, one_mul]
  · intro x
    obtain ⟨s, hs, ho, hx⟩ := hc (p x)
    have hn : p ⁻¹' s ∈ 𝓝 x := (ho.preimage p.continuous).mem_nhds hx
    obtain ⟨u, hu, d⟩ := thick hn
    refine ⟨u, hu, ?_⟩
    rintro a ha b hb ⟨A, A₀, H⟩
    let B (t : I) := if t ≤ a then A t else A a * R (seg p a t)
    have e₁ (t : I) (ht : t ≤ a) : B t = A t := ite_eq_left ht
    have e₂ (t : I) (ht : a ≤ t) : B t = A a * R (seg p a t) := by
      by_cases h : t ≤ a
      · have e := le_antisymm h ht
        subst t
        rw [e₁ _ le_rfl, segSame, h₀, mul_one]
      · exact ite_eq_right h
    refine ⟨B, (e₁ 0 (bottomI a)).trans A₀, ?_⟩
    intro c e hce heb v hv h
    rcases le_total e a with hea | hae
    · rw [e₁ _ (hce.trans hea), e₁ _ hea]
      exact H c e hce hea v hv h
    · rw [e₂ _ hae]
      rcases le_total c a with hca | hac
      · rw [e₁ _ hca, ← add c a e hca hae v hv h, ← mul_assoc]
        rw [H c a hca le_rfl v hv (fun t hct hta => h t hct (hta.trans hae))]
      · rw [e₂ _ hac, mul_assoc]
        rw [add a c e hac hce s hs (fun t hat hte => d a ha b hb t hat (hte.trans heb))]

private def subBox (h : C(I × I, X)) (a b c d : I) : C(I × I, X) :=
  ⟨fun z => h (blend a b z.1, blend c d z.2), by fun_prop⟩

private theorem smallBox {D : Set (Set X)} (R : C(I, X) → G)
    (hsq : ∀ h : C(I × I, X), ∀ s ∈ D, (∀ t, h t ∈ s) → Box R h)
    (h : C(I × I, X)) (a b c d : I) (hab : a ≤ b) (hcd : c ≤ d)
    (s : Set X) (hs : s ∈ D)
    (hr : ∀ z w : I, a ≤ z → z ≤ b → c ≤ w → w ≤ d → h (z, w) ∈ s) :
    R (seg (row h c) a b) * R (seg (col h b) c d) =
      R (seg (col h a) c d) * R (seg (row h d) a b) := by
  let q := subBox h a b c d
  have e := hsq q s hs (fun z => hr _ _ (blendBetween hab z.1).1
    (blendBetween hab z.1).2 (blendBetween hcd z.2).1 (blendBetween hcd z.2).2)
  have r₀ : row q 0 = seg (row h c) a b := by
    apply ContinuousMap.ext
    intro t
    change h (blend a b t, blend c d 0) = h (blend a b t, c)
    rw [blendStart]
  have r₁ : row q 1 = seg (row h d) a b := by
    apply ContinuousMap.ext
    intro t
    change h (blend a b t, blend c d 1) = h (blend a b t, d)
    rw [blendEnd]
  have c₀ : col q 0 = seg (col h a) c d := by
    apply ContinuousMap.ext
    intro t
    change h (blend a b 0, blend c d t) = h (a, blend c d t)
    rw [blendStart]
  have c₁ : col q 1 = seg (col h b) c d := by
    apply ContinuousMap.ext
    intro t
    change h (blend a b 1, blend c d t) = h (b, blend c d t)
    rw [blendEnd]
  unfold Box at e
  rw [r₀, r₁, c₀, c₁] at e
  exact e

private theorem integratedSquare {D : Set (Set X)} (hc : Covers D)
    (R : C(I, X) → G)
    (hsq : ∀ h : C(I × I, X), ∀ s ∈ D, (∀ t, h t ∈ s) → Box R h)
    (A : C(I, X) → I → G) (ha : ∀ p, PartialRun D R p 1 (A p))
    (h : C(I × I, X)) :
    A (row h 0) 1 * A (col h 1) 1 = A (col h 0) 1 * A (row h 1) 1 := by
  let M (p : C(I, X)) (a b : I) := (A p a)⁻¹ * A p b
  have comp (p : C(I, X)) (a b c : I) : M p a b * M p b c = M p a c := by
    unfold M
    group
  have sm (p : C(I, X)) (a b : I) (hab : a ≤ b) (s : Set X) (hs : s ∈ D)
      (hp : ∀ t : I, a ≤ t → t ≤ b → p t ∈ s) : M p a b = R (seg p a b) := by
    have e := (ha p).2 a b hab (topI b) s hs hp
    unfold M
    rw [← e]
    group
  let P (a b c d : I) := M (row h c) a b * M (col h b) c d =
    M (col h a) c d * M (row h d) a b
  have whole : P 0 1 0 1 := by
    apply grid
    · intro a b e c d h₁ h₂
      unfold P at h₁ h₂ ⊢
      rw [← comp (row h c) a b e, ← comp (row h d) a b e]
      exact pasteEq h₁ h₂
    · intro a b c d e h₁ h₂
      unfold P at h₁ h₂ ⊢
      rw [← comp (col h b) c d e, ← comp (col h a) c d e]
      exact (pasteEq h₁.symm h₂.symm).symm
    · intro x y
      obtain ⟨s, hs, ho, hxy⟩ := hc (h (x, y))
      have hn : h ⁻¹' s ∈ 𝓝 (x, y) := (ho.preimage h.continuous).mem_nhds hxy
      obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hn
      refine ⟨u, hu, v, hv, ?_⟩
      intro a b c d hab hcd hu' hv'
      have hr (z w : I) (haz : a ≤ z) (hzb : z ≤ b) (hcw : c ≤ w) (hwd : w ≤ d) :
          h (z, w) ∈ s := huv ⟨hu' z haz hzb, hv' w hcw hwd⟩
      unfold P
      rw [sm (row h c) a b hab s hs (fun t l r => hr t c l r le_rfl hcd),
        sm (col h b) c d hcd s hs (fun t l r => hr b t hab le_rfl l r),
        sm (col h a) c d hcd s hs (fun t l r => hr a t le_rfl hab l r),
        sm (row h d) a b hab s hs (fun t l r => hr t d l r hcd le_rfl)]
      exact smallBox R hsq h a b c d hab hcd s hs hr
  have e (p : C(I, X)) : M p 0 1 = A p 1 := by
    unfold M
    rw [(ha p).1, inv_one, one_mul]
  unfold P at whole
  simpa only [e] using whole

private theorem extendRaw {D : Set (Set X)} (hc : Covers D)
    (R : C(I, X) → G) (h₀ : ∀ x, R (ContinuousMap.const I x) = 1)
    (hsq : ∀ h : C(I × I, X), ∀ s ∈ D, (∀ t, h t ∈ s) → Box R h) :
    ∃ T : Flat X G, ∀ s ∈ D, ∀ p : C(I, X), (∀ t, p t ∈ s) → T.run p = R p := by
  let A : C(I, X) → I → G := fun p => (integrate hc R h₀ hsq p).choose
  have ha (p : C(I, X)) : PartialRun D R p 1 (A p) :=
    (integrate hc R h₀ hsq p).choose_spec
  have e (s : Set X) (hs : s ∈ D) (p : C(I, X)) (hp : ∀ t, p t ∈ s) :
      A p 1 = R p := by
    have h := (ha p).2 0 1 (bottomI 1) le_rfl s hs (fun t _ _ => hp t)
    rw [(ha p).1, segFull, one_mul] at h
    exact h.symm
  refine ⟨⟨fun p => A p 1, ?_, integratedSquare hc R hsq A ha⟩, e⟩
  intro x
  obtain ⟨s, hs, _, hx⟩ := hc x
  exact (e s hs (ContinuousMap.const I x) (fun _ => hx)).trans (h₀ x)

def inside {s : Set X} (p : C(Y, X)) (h : ∀ t, p t ∈ s) : C(Y, s) :=
  ⟨fun t => ⟨p t, h t⟩, p.continuous.subtype_mk h⟩

private theorem glue {U V : Set X} (hc : Covers ({U, V} : Set (Set X)))
    (L : Flat U G) (R : Flat V G)
    (agree : ∀ p : C(I, X), ∀ (hu : ∀ t, p t ∈ U) (hv : ∀ t, p t ∈ V),
      L.run (inside p hu) = R.run (inside p hv)) :
    ∃ T : Flat X G,
      (∀ p : C(I, X), ∀ h : ∀ t, p t ∈ U, T.run p = L.run (inside p h)) ∧
      (∀ p : C(I, X), ∀ h : ∀ t, p t ∈ V, T.run p = R.run (inside p h)) := by
  classical
  let F (p : C(I, X)) := if hu : ∀ t, p t ∈ U then L.run (inside p hu)
    else if hv : ∀ t, p t ∈ V then R.run (inside p hv) else 1
  have fL (p : C(I, X)) (h : ∀ t, p t ∈ U) : F p = L.run (inside p h) := dite_eq_left h
  have fR (p : C(I, X)) (h : ∀ t, p t ∈ V) : F p = R.run (inside p h) := by
    by_cases hu : ∀ t, p t ∈ U
    · exact (fL p hu).trans (agree p hu h)
    · unfold F
      rw [dite_eq_right hu, dite_eq_left h]
  have fixed (x : X) : F (ContinuousMap.const I x) = 1 := by
    obtain ⟨s, hs, _, hx⟩ := hc x
    have e : s = U ∨ s = V := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs
    rcases e with e | e
    · subst s
      exact (fL _ (fun _ => hx)).trans (L.fixed ⟨x, hx⟩)
    · subst s
      exact (fR _ (fun _ => hx)).trans (R.fixed ⟨x, hx⟩)
  have sq (h : C(I × I, X)) (s : Set X) (hs : s ∈ ({U, V} : Set (Set X)))
      (hh : ∀ t, h t ∈ s) : Box F h := by
    have e : s = U ∨ s = V := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs
    unfold Box
    rcases e with e | e
    · subst s
      rw [fL (row h 0) (fun t => hh (t, 0)), fL (col h 1) (fun t => hh (1, t)),
        fL (col h 0) (fun t => hh (0, t)), fL (row h 1) (fun t => hh (t, 1))]
      exact L.square (inside h hh)
    · subst s
      rw [fR (row h 0) (fun t => hh (t, 0)), fR (col h 1) (fun t => hh (1, t)),
        fR (col h 0) (fun t => hh (0, t)), fR (row h 1) (fun t => hh (t, 1))]
      exact R.square (inside h hh)
  obtain ⟨T, ht⟩ := extendRaw hc F fixed sq
  exact ⟨T, fun p h => (ht U (by simp) p h).trans (fL p h),
    fun p h => (ht V (by simp) p h).trans (fR p h)⟩

private theorem globalRelated {D : Set (Set X)} (hc : Covers D)
    (T S : Flat X G) (k : X → G)
    (h : ∀ s ∈ D, ∀ p : C(I, X), (∀ t, p t ∈ s) →
      T.run p * k (p 1) = k (p 0) * S.run p) : Related T S k := by
  intro p
  let P (a b : I) := T.run (seg p a b) * k (p b) = k (p a) * S.run (seg p a b)
  have e : P 0 1 := by
    apply stitch P
    · intro a b c h₁ h₂
      unfold P at h₁ h₂ ⊢
      rw [← T.cut p a b c, ← S.cut p a b c]
      exact pasteEq h₁ h₂
    · intro x
      obtain ⟨s, hs, ho, hx⟩ := hc (p x)
      refine ⟨p ⁻¹' s, (ho.preimage p.continuous).mem_nhds hx, ?_⟩
      intro a b hab hp
      have he := h s hs (seg p a b) (fun t =>
        hp _ (blendBetween hab t).1 (blendBetween hab t).2)
      rw [segStart, segEnd] at he
      exact he
  simpa only [P, segFull] using e

/-! The actual double mapping cylinder, with its final topology. -/

inductive Tube {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] (f : C(Z, A)) (g : C(Z, B)) : Type where
  | l (a : A)
  | r (b : B)
  | m (z : Z) (t : I) (h₀ : t ≠ 0) (h₁ : t ≠ 1)

namespace Tube

variable {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace Z] {f : C(Z, A)} {g : C(Z, B)}

def band (f : C(Z, A)) (g : C(Z, B)) (p : Z × I) : Tube f g :=
  if h₀ : p.2 = 0 then l (f p.1)
  else if h₁ : p.2 = 1 then r (g p.1)
  else m p.1 p.2 h₀ h₁

@[simp] theorem bandZero (f : C(Z, A)) (g : C(Z, B)) (z : Z) :
    band f g (z, 0) = l (f z) := by simp [band]

@[simp] theorem bandOne (f : C(Z, A)) (g : C(Z, B)) (z : Z) :
    band f g (z, 1) = r (g z) := by simp [band, endsNe.symm]

theorem bandMid (f : C(Z, A)) (g : C(Z, B)) (z : Z) (t : I)
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) : band f g (z, t) = m z t h₀ h₁ := by
  simp [band, h₀, h₁]

private theorem openUnion {P Q : Type} [TopologicalSpace P] (j : P → Q)
    (s : Set (Set Q)) (h : ∀ u ∈ s, IsOpen (j ⁻¹' u)) : IsOpen (j ⁻¹' ⋃₀ s) := by
  have e : j ⁻¹' ⋃₀ s = ⋃ u ∈ s, j ⁻¹' u := by
    apply Set.ext
    intro x
    simp
  rw [e]
  exact isOpen_iUnion (fun u => isOpen_iUnion (fun hu => h u hu))

instance (f : C(Z, A)) (g : C(Z, B)) : TopologicalSpace (Tube f g) where
  IsOpen s := IsOpen ((l : A → Tube f g) ⁻¹' s) ∧
    IsOpen ((r : B → Tube f g) ⁻¹' s) ∧ IsOpen (band f g ⁻¹' s)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ, isOpen_univ⟩
  isOpen_inter _ _ h k := ⟨h.1.inter k.1, h.2.1.inter k.2.1, h.2.2.inter k.2.2⟩
  isOpen_sUnion s h := ⟨openUnion _ s (fun u hu => (h u hu).1),
    openUnion _ s (fun u hu => (h u hu).2.1), openUnion _ s (fun u hu => (h u hu).2.2)⟩

private theorem openIff (s : Set (Tube f g)) : IsOpen s ↔
    IsOpen ((l : A → Tube f g) ⁻¹' s) ∧ IsOpen ((r : B → Tube f g) ⁻¹' s) ∧
    IsOpen (band f g ⁻¹' s) := Iff.rfl

def inL (f : C(Z, A)) (g : C(Z, B)) : C(A, Tube f g) :=
  ⟨l, continuous_def.mpr (fun _ h => ((openIff _).mp h).1)⟩

def inR (f : C(Z, A)) (g : C(Z, B)) : C(B, Tube f g) :=
  ⟨r, continuous_def.mpr (fun _ h => ((openIff _).mp h).2.1)⟩

def bandMap (f : C(Z, A)) (g : C(Z, B)) : C(Z × I, Tube f g) :=
  ⟨band f g, continuous_def.mpr (fun _ h => ((openIff _).mp h).2.2)⟩

theorem test {k : Tube f g → Y} (hl : Continuous (fun a => k (l a)))
    (hr : Continuous (fun b => k (r b))) (hm : Continuous (fun z => k (band f g z))) :
    Continuous k :=
  continuous_def.mpr (fun _ hs => (openIff _).mpr
    ⟨hs.preimage hl, hs.preimage hr, hs.preimage hm⟩)

def span (f : C(Z, A)) (g : C(Z, B)) (z : Z) : C(I, Tube f g) :=
  (bandMap f g).comp ⟨fun t => (z, t), by fun_prop⟩

@[simp] theorem spanZero (f : C(Z, A)) (g : C(Z, B)) (z : Z) :
    span f g z 0 = l (f z) := bandZero f g z

@[simp] theorem spanOne (f : C(Z, A)) (g : C(Z, B)) (z : Z) :
    span f g z 1 = r (g z) := bandOne f g z

def spoke (f : C(Z, A)) (g : C(Z, B)) (z : Z) (t : I) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    Path (l (f z) : Tube f g) (m z t h₀ h₁) :=
  ⟨seg (span f g z) 0 t,
    (segStart (span f g z) 0 t).trans (spanZero f g z),
    (segEnd (span f g z) 0 t).trans (bandMid f g z t h₀ h₁)⟩

def UL (f : C(Z, A)) (g : C(Z, B)) : Set (Tube f g) :=
  {x | match x with | .l _ => True | .r _ => False | .m _ _ _ _ => True}

def UR (f : C(Z, A)) (g : C(Z, B)) : Set (Tube f g) :=
  {x | match x with | .l _ => False | .r _ => True | .m _ _ _ _ => True}

private theorem bandL (f : C(Z, A)) (g : C(Z, B)) (z : Z) (t : I) :
    band f g (z, t) ∈ UL f g ↔ t ≠ 1 := by
  by_cases h₀ : t = 0
  · subst t
    rw [bandZero]
    exact ⟨fun _ => endsNe, fun _ => trivial⟩
  by_cases h₁ : t = 1
  · subst t
    rw [bandOne]
    exact ⟨fun h => False.elim h, fun h => h rfl⟩
  rw [bandMid f g z t h₀ h₁]
  exact ⟨fun _ => h₁, fun _ => trivial⟩

private theorem bandR (f : C(Z, A)) (g : C(Z, B)) (z : Z) (t : I) :
    band f g (z, t) ∈ UR f g ↔ t ≠ 0 := by
  by_cases h₀ : t = 0
  · subst t
    rw [bandZero]
    exact ⟨fun h => False.elim h, fun h => h rfl⟩
  by_cases h₁ : t = 1
  · subst t
    rw [bandOne]
    exact ⟨fun _ => endsNe.symm, fun _ => trivial⟩
  rw [bandMid f g z t h₀ h₁]
  exact ⟨fun _ => h₀, fun _ => trivial⟩

private theorem openL (f : C(Z, A)) (g : C(Z, B)) : IsOpen (UL f g) := by
  refine (openIff _).mpr ⟨isOpen_univ, isOpen_empty, ?_⟩
  have e : band f g ⁻¹' UL f g = (Prod.snd : Z × I → I) ⁻¹' ({1} : Set I)ᶜ := by
    apply Set.ext
    rintro ⟨z, t⟩
    exact bandL f g z t
  rw [e]
  exact isClosed_singleton.isOpen_compl.preimage continuous_snd

private theorem openR (f : C(Z, A)) (g : C(Z, B)) : IsOpen (UR f g) := by
  refine (openIff _).mpr ⟨isOpen_empty, isOpen_univ, ?_⟩
  have e : band f g ⁻¹' UR f g = (Prod.snd : Z × I → I) ⁻¹' ({0} : Set I)ᶜ := by
    apply Set.ext
    rintro ⟨z, t⟩
    exact bandR f g z t
  rw [e]
  exact isClosed_singleton.isOpen_compl.preimage continuous_snd

private theorem cover (f : C(Z, A)) (g : C(Z, B)) :
    Covers ({UL f g, UR f g} : Set (Set (Tube f g))) := by
  intro x
  cases x with
  | l a => exact ⟨UL f g, by simp, openL f g, trivial⟩
  | r b => exact ⟨UR f g, by simp, openR f g, trivial⟩
  | m z t h₀ h₁ => exact ⟨UL f g, by simp, openL f g, trivial⟩

private def HasLift {W : Type} [TopologicalSpace W] {s : Set X}
    (k : s → Y) (j : W → X) : Prop :=
  (∀ w, j w ∉ s) ∨ ∃ d : C(W, Y), ∀ w (hw : j w ∈ s), k ⟨j w, hw⟩ = d w

private theorem openLift {W : Type} [TopologicalSpace W] {s : Set X}
    (hs : IsOpen s) (k : s → Y) {j : W → X} (hj : Continuous j)
    (he : HasLift k j) {o : Set Y} (ho : IsOpen o) :
    IsOpen (j ⁻¹' {x | ∃ hx : x ∈ s, k ⟨x, hx⟩ ∈ o}) := by
  rcases he with ha | ⟨d, hd⟩
  · have e : j ⁻¹' {x | ∃ hx : x ∈ s, k ⟨x, hx⟩ ∈ o} = ∅ := by
      apply Set.ext
      intro w
      constructor
      · rintro ⟨hw, _⟩
        exact False.elim (ha w hw)
      · intro h
        exact False.elim h
    rw [e]
    exact isOpen_empty
  · have e : j ⁻¹' {x | ∃ hx : x ∈ s, k ⟨x, hx⟩ ∈ o} = j ⁻¹' s ∩ d ⁻¹' o := by
      apply Set.ext
      intro w
      change (∃ hw : j w ∈ s, k ⟨j w, hw⟩ ∈ o) ↔ j w ∈ s ∧ d w ∈ o
      constructor
      · rintro ⟨hw, hk⟩
        rw [hd] at hk
        exact ⟨hw, hk⟩
      · rintro ⟨hw, h⟩
        exact ⟨hw, by rw [hd]; exact h⟩
    rw [e]
    exact (hs.preimage hj).inter (ho.preimage d.continuous)

private theorem partCont {s : Set (Tube f g)} (hs : IsOpen s) {k : s → Y}
    (hl : HasLift k (l : A → Tube f g)) (hr : HasLift k (r : B → Tube f g))
    (hm : HasLift k (band f g)) : Continuous k := by
  apply continuous_def.mpr
  intro o ho
  let v := {x | ∃ h : x ∈ s, k ⟨x, h⟩ ∈ o}
  have hv : IsOpen v := (openIff _).mpr
    ⟨openLift hs k (inL f g).continuous hl ho,
      openLift hs k (inR f g).continuous hr ho,
      openLift hs k (bandMap f g).continuous hm ho⟩
  have e : k ⁻¹' o = (Subtype.val : s → Tube f g) ⁻¹' v := by
    apply Set.ext
    intro x
    constructor
    · intro h
      exact ⟨x.2, h⟩
    · rintro ⟨_, h⟩
      exact h
  rw [e]
  exact hv.preimage continuous_subtype_val

private def lData : UL f g → A × C(I, Tube f g)
  | ⟨.l a, _⟩ => (a, ContinuousMap.const I (.l a))
  | ⟨.r _, h⟩ => False.elim h
  | ⟨.m z t _ _, _⟩ => (f z, seg (span f g z) 0 t)

private def rData : UR f g → B × C(I, Tube f g)
  | ⟨.l _, h⟩ => False.elim h
  | ⟨.r b, _⟩ => (b, ContinuousMap.const I (.r b))
  | ⟨.m z t _ _, _⟩ => (g z, seg (span f g z) t 1)

private theorem lDataBand (f : C(Z, A)) (g : C(Z, B)) (z : Z) (t : I) :
    ∀ h : band f g (z, t) ∈ UL f g,
      lData ⟨band f g (z, t), h⟩ = (f z, seg (span f g z) 0 t) := by
  by_cases h₀ : t = 0
  · subst t
    rw [bandZero]
    intro h
    rw [segSame, spanZero]
    rfl
  by_cases h₁ : t = 1
  · subst t
    rw [bandOne]
    exact fun h => False.elim h
  rw [bandMid f g z t h₀ h₁]
  exact fun _ => rfl

private theorem rDataBand (f : C(Z, A)) (g : C(Z, B)) (z : Z) (t : I) :
    ∀ h : band f g (z, t) ∈ UR f g,
      rData ⟨band f g (z, t), h⟩ = (g z, seg (span f g z) t 1) := by
  by_cases h₀ : t = 0
  · subst t
    rw [bandZero]
    exact fun h => False.elim h
  by_cases h₁ : t = 1
  · subst t
    rw [bandOne]
    intro h
    rw [segSame, spanOne]
    rfl
  rw [bandMid f g z t h₀ h₁]
  exact fun _ => rfl

private def cuts (f : C(Z, A)) (g : C(Z, B)) (a b : C(Z × I, I)) :
    C(Z × I, C(I, Tube f g)) := by
  let h : C((Z × I) × I, Tube f g) :=
    ⟨fun x => band f g (x.1.1, blend (a x.1) (b x.1) x.2), by
      have ht : Continuous (fun x : (Z × I) × I => blend (a x.1) (b x.1) x.2) :=
        blendCont (a.continuous.comp continuous_fst) (b.continuous.comp continuous_fst)
          continuous_snd
      exact (bandMap f g).continuous.comp ((continuous_fst.comp continuous_fst).prodMk ht)⟩
  exact h.curry

private theorem lDataCont (f : C(Z, A)) (g : C(Z, B)) :
    Continuous (lData (f := f) (g := g)) := by
  apply partCont (openL f g)
  · let h : C(A × I, Tube f g) :=
      ⟨fun x => l x.1, (inL f g).continuous.comp continuous_fst⟩
    exact Or.inr ⟨⟨fun a => (a, h.curry a), continuous_id.prodMk h.curry.continuous⟩,
      fun _ _ => rfl⟩
  · exact Or.inl (fun _ h => h)
  · let y : C(Z × I, I) := ⟨Prod.snd, continuous_snd⟩
    let w := cuts f g (ContinuousMap.const _ 0) y
    refine Or.inr ⟨⟨fun q => (f q.1, w q),
      (f.continuous.comp continuous_fst).prodMk w.continuous⟩, ?_⟩
    rintro ⟨z, t⟩
    exact lDataBand f g z t

private theorem rDataCont (f : C(Z, A)) (g : C(Z, B)) :
    Continuous (rData (f := f) (g := g)) := by
  apply partCont (openR f g)
  · exact Or.inl (fun _ h => h)
  · let h : C(B × I, Tube f g) :=
      ⟨fun x => r x.1, (inR f g).continuous.comp continuous_fst⟩
    exact Or.inr ⟨⟨fun b => (b, h.curry b), continuous_id.prodMk h.curry.continuous⟩,
      fun _ _ => rfl⟩
  · let y : C(Z × I, I) := ⟨Prod.snd, continuous_snd⟩
    let w := cuts f g y (ContinuousMap.const _ 1)
    refine Or.inr ⟨⟨fun q => (g q.1, w q),
      (g.continuous.comp continuous_fst).prodMk w.continuous⟩, ?_⟩
    rintro ⟨z, t⟩
    exact rDataBand f g z t

def projL (f : C(Z, A)) (g : C(Z, B)) : C(UL f g, A) :=
  ⟨fun x => (lData x).1, continuous_fst.comp (lDataCont f g)⟩

def projR (f : C(Z, A)) (g : C(Z, B)) : C(UR f g, B) :=
  ⟨fun x => (rData x).1, continuous_fst.comp (rDataCont f g)⟩

def radL (f : C(Z, A)) (g : C(Z, B)) : C(UL f g, C(I, Tube f g)) :=
  ⟨fun x => (lData x).2, continuous_snd.comp (lDataCont f g)⟩

def radR (f : C(Z, A)) (g : C(Z, B)) : C(UR f g, C(I, Tube f g)) :=
  ⟨fun x => (rData x).2, continuous_snd.comp (rDataCont f g)⟩

private theorem radialL (x : UL f g) :
    radL f g x 0 = inL f g (projL f g x) ∧ radL f g x 1 = x.val := by
  rcases x with ⟨x, h⟩
  cases x with
  | l a => exact ⟨rfl, rfl⟩
  | r b => exact False.elim h
  | m z t h₀ h₁ =>
    change seg (span f g z) 0 t 0 = l (f z) ∧ seg (span f g z) 0 t 1 = m z t h₀ h₁
    rw [segStart, spanZero, segEnd]
    exact ⟨rfl, bandMid f g z t h₀ h₁⟩

private theorem radialR (x : UR f g) :
    radR f g x 0 = x.val ∧ radR f g x 1 = inR f g (projR f g x) := by
  rcases x with ⟨x, h⟩
  cases x with
  | l a => exact False.elim h
  | r b => exact ⟨rfl, rfl⟩
  | m z t h₀ h₁ =>
    change seg (span f g z) t 1 0 = m z t h₀ h₁ ∧ seg (span f g z) t 1 1 = r (g z)
    rw [segStart, segEnd, spanOne]
    exact ⟨bandMid f g z t h₀ h₁, rfl⟩

def middle (f : C(Z, A)) (g : C(Z, B)) : Set (Tube f g) := UL f g ∩ UR f g

private def axisFn : middle f g → Z
  | ⟨.l _, h⟩ => False.elim h.2
  | ⟨.r _, h⟩ => False.elim h.1
  | ⟨.m z _ _ _, _⟩ => z

def axis (f : C(Z, A)) (g : C(Z, B)) : C(middle f g, Z) := by
  refine ⟨axisFn, ?_⟩
  apply partCont ((openL f g).inter (openR f g))
  · exact Or.inl (fun _ h => h.2)
  · exact Or.inl (fun _ h => h.1)
  · refine Or.inr ⟨⟨Prod.fst, continuous_fst⟩, ?_⟩
    rintro ⟨z, t⟩
    by_cases h₀ : t = 0
    · subst t
      rw [bandZero]
      exact fun h => False.elim h.2
    by_cases h₁ : t = 1
    · subst t
      rw [bandOne]
      exact fun h => False.elim h.1
    rw [bandMid f g z t h₀ h₁]
    exact fun _ => rfl

private def weight (k : Z → G) : Tube f g → G
  | .l _ => 1
  | .r _ => 1
  | .m z _ _ _ => k z

private theorem overlap (k : Z → G) (x : Tube f g) (hl : x ∈ UL f g) (hr : x ∈ UR f g) :
    projL f g ⟨x, hl⟩ = f (axis f g ⟨x, hl, hr⟩) ∧
    projR f g ⟨x, hr⟩ = g (axis f g ⟨x, hl, hr⟩) ∧
    weight k x = k (axis f g ⟨x, hl, hr⟩) := by
  cases x with
  | l a => exact False.elim hr
  | r b => exact False.elim hl
  | m z t h₀ h₁ => exact ⟨rfl, rfl, rfl⟩

/-- Existence in the van Kampen calculation. The transition function on
the overlap is exactly the transport along each full radial interval. -/
theorem create (L : Flat A G) (R : Flat B G) (k : Z → G)
    (hk : Related (L.pull f) (R.pull g) k) :
    ∃ T : Flat (Tube f g) G,
      (∀ p : C(I, A), T.run ((inL f g).comp p) = L.run p) ∧
      (∀ z : Z, T.run (span f g z) = k z) := by
  let V := (R.pull (projR f g)).adjust (fun x => weight k x.val)
  have agree (p : C(I, Tube f g)) (hl : ∀ t, p t ∈ UL f g) (hr : ∀ t, p t ∈ UR f g) :
      (L.pull (projL f g)).run (inside p hl) = V.run (inside p hr) := by
    let q := (axis f g).comp (inside (s := middle f g) p (fun t => ⟨hl t, hr t⟩))
    have d (t : I) := overlap k (p t) (hl t) (hr t)
    have lq : (projL f g).comp (inside p hl) = f.comp q :=
      ContinuousMap.ext (fun t => (d t).1)
    have rq : (projR f g).comp (inside p hr) = g.comp q :=
      ContinuousMap.ext (fun t => (d t).2.1)
    have wq (t : I) : weight k (p t) = k (q t) := (d t).2.2
    have h := hk q
    change L.run (f.comp q) * k (q 1) = k (q 0) * R.run (g.comp q) at h
    change L.run ((projL f g).comp (inside p hl)) =
      weight k (p 0) * R.run ((projR f g).comp (inside p hr)) * (weight k (p 1))⁻¹
    rw [lq, rq, wq, wq, ← h]
    group
  obtain ⟨T, hL, hR⟩ := glue (cover f g) (L.pull (projL f g)) V agree
  refine ⟨T, ?_, ?_⟩
  · intro p
    exact hL ((inL f g).comp p) (fun _ => trivial)
  · intro z
    let p := span f g z
    have hl : ∀ t, seg p 0 half t ∈ UL f g := by
      intro t
      apply (bandL f g z (blend 0 half t)).mpr
      exact ne_of_lt (lt_of_le_of_lt (blendBetween (bottomI half) t).2 halfLt)
    have hr : ∀ t, seg p half 1 t ∈ UR f g := by
      intro t
      apply (bandR f g z (blend half 1 t)).mpr
      exact ne_of_gt (lt_of_lt_of_le halfPos (blendBetween (topI half) t).1)
    have pl : (projL f g).comp (inside (seg p 0 half) hl) = ContinuousMap.const I (f z) := by
      apply ContinuousMap.ext
      intro t
      exact congrArg Prod.fst (lDataBand f g z (blend 0 half t) (hl t))
    have pr : (projR f g).comp (inside (seg p half 1) hr) = ContinuousMap.const I (g z) := by
      apply ContinuousMap.ext
      intro t
      exact congrArg Prod.fst (rDataBand f g z (blend half 1 t) (hr t))
    have wm : weight k (p half) = k z := by
      change weight k (band f g (z, half)) = k z
      rw [bandMid f g z half (ne_of_gt halfPos) (ne_of_lt halfLt)]
      rfl
    have we : weight k (p 1) = 1 := by
      change weight k (span f g z 1) = 1
      rw [spanOne]
      rfl
    have e := T.cut p 0 half 1
    rw [segFull] at e
    change T.run p = k z
    rw [← e, hL _ hl, hR _ hr]
    change L.run ((projL f g).comp (inside (seg p 0 half) hl)) *
      (weight k (seg p half 1 0) * R.run ((projR f g).comp (inside (seg p half 1) hr)) *
        (weight k (seg p half 1 1))⁻¹) = k z
    rw [pl, pr, L.fixed, R.fixed, segStart, segEnd, wm, we]
    group

theorem spanRelated (T : Flat (Tube f g) G) :
    Related ((T.pull (inL f g)).pull f) ((T.pull (inR f g)).pull g)
      (fun z => T.run (span f g z)) := by
  intro p
  let h : C(I × I, Tube f g) := ⟨fun z => band f g (p z.1, z.2),
    (bandMap f g).continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have a : row h 0 = (inL f g).comp (f.comp p) :=
    ContinuousMap.ext (fun t => bandZero f g (p t))
  have b : row h 1 = (inR f g).comp (g.comp p) :=
    ContinuousMap.ext (fun t => bandOne f g (p t))
  have e := T.square h
  rw [a, b] at e
  exact e

private def inclSet (s : Set X) : C(s, X) := ⟨Subtype.val, continuous_subtype_val⟩

private theorem slideL (T : Flat (Tube f g) G) (p : C(I, UL f g)) :
    (T.pull (inL f g)).run ((projL f g).comp p) * T.run (radL f g (p 1)) =
      T.run (radL f g (p 0)) * T.run ((inclSet (UL f g)).comp p) := by
  let h := ((radL f g).comp p).uncurry
  have a : row h 0 = (inL f g).comp ((projL f g).comp p) :=
    ContinuousMap.ext (fun t => (radialL (p t)).1)
  have b : row h 1 = (inclSet (UL f g)).comp p :=
    ContinuousMap.ext (fun t => (radialL (p t)).2)
  have e := T.square h
  rw [a, b] at e
  exact e

private theorem slideR (T : Flat (Tube f g) G) (p : C(I, UR f g)) :
    T.run ((inclSet (UR f g)).comp p) * T.run (radR f g (p 1)) =
      T.run (radR f g (p 0)) * (T.pull (inR f g)).run ((projR f g).comp p) := by
  let h := ((radR f g).comp p).uncurry
  have a : row h 0 = (inclSet (UR f g)).comp p :=
    ContinuousMap.ext (fun t => (radialR (p t)).1)
  have b : row h 1 = (inR f g).comp ((projR f g).comp p) :=
    ContinuousMap.ext (fun t => (radialR (p t)).2)
  have e := T.square h
  rw [a, b] at e
  exact e

private theorem turn {t u t' u' x y x' y' a b c d : G}
    (e : t * y = x * u) (e' : t' * y' = x' * u')
    (l : x * c = a * x') (r : y * d = b * y') :
    t * b = a * t' ↔ u * d = c * u' := by
  have h₁ : x * (u * d) = t * b * y' := by
    rw [← mul_assoc, ← e, mul_assoc, r, ← mul_assoc]
  have h₂ : x * (c * u') = a * t' * y' := by
    rw [← mul_assoc, l, mul_assoc, ← e', ← mul_assoc]
  constructor
  · intro h
    have v : x * (u * d) = x * (c * u') := by rw [h₁, h₂, h]
    exact mul_left_cancel v
  · intro h
    have v : t * b * y' = a * t' * y' := by rw [← h₁, ← h₂, h]
    exact mul_right_cancel v

/-- Uniqueness in the van Kampen calculation, including basepoint transport. -/
theorem compare (T S : Flat (Tube f g) G) (a : A → G) (b : B → G)
    (ha : Related (T.pull (inL f g)) (S.pull (inL f g)) a)
    (hb : Related (T.pull (inR f g)) (S.pull (inR f g)) b)
    (hk : ∀ z, T.run (span f g z) * b (g z) = a (f z) * S.run (span f g z)) :
    ∃ k : Tube f g → G, Related T S k ∧ ∀ x, k (inL f g x) = a x := by
  let k : Tube f g → G := fun w => match w with
    | .l x => a x
    | .r y => b y
    | .m z t _ _ => (T.run (seg (span f g z) 0 t))⁻¹ *
        (a (f z) * S.run (seg (span f g z) 0 t))
  have kl (x : UL f g) : T.run (radL f g x) * k x.val =
      a (projL f g x) * S.run (radL f g x) := by
    rcases x with ⟨x, h⟩
    cases x with
    | l x =>
      change T.run (ContinuousMap.const I (l x)) * a x =
        a x * S.run (ContinuousMap.const I (l x))
      rw [T.fixed, S.fixed, one_mul, mul_one]
    | r y => exact False.elim h
    | m z t h₀ h₁ =>
      let p := seg (span f g z) 0 t
      change T.run p * ((T.run p)⁻¹ * (a (f z) * S.run p)) = a (f z) * S.run p
      group
  have kr (x : UR f g) : T.run (radR f g x) * b (projR f g x) =
      k x.val * S.run (radR f g x) := by
    rcases x with ⟨x, h⟩
    cases x with
    | l x => exact False.elim h
    | r y =>
      change T.run (ContinuousMap.const I (r y)) * b y =
        b y * S.run (ContinuousMap.const I (r y))
      rw [T.fixed, S.fixed, one_mul, mul_one]
    | m z t h₀ h₁ =>
      let p := span f g z
      let u := seg p 0 t
      let v := seg p t 1
      have et : T.run u * T.run v = T.run p := by
        simpa only [segFull] using T.cut p 0 t 1
      have es : S.run u * S.run v = S.run p := by
        simpa only [segFull] using S.cut p 0 t 1
      change T.run v * b (g z) = ((T.run u)⁻¹ * (a (f z) * S.run u)) * S.run v
      calc
        _ = (T.run u)⁻¹ * ((T.run u * T.run v) * b (g z)) := by group
        _ = _ := by rw [et, hk z, ← es]; group
  refine ⟨k, ?_, fun _ => rfl⟩
  apply globalRelated (cover f g) T S k
  intro s hs p hp
  have e : s = UL f g ∨ s = UR f g := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs
  rcases e with e | e
  · subst s
    let q := inside p hp
    exact (turn (slideL T q) (slideL S q) (kl (q 0)) (kl (q 1))).mp
      (ha ((projL f g).comp q))
  · subst s
    let q := inside p hp
    exact (turn (slideR T q) (slideR S q) (kr (q 0)) (kr (q 1))).mpr
      (hb ((projR f g).comp q))

end Tube

/-! A bouquet of oriented intervals with identified endpoints. -/

structure Isolated (E : Type) where
  val : E

instance {E : Type} : TopologicalSpace (Isolated E) := ⊥
instance {E : Type} : DiscreteTopology (Isolated E) := ⟨rfl⟩

private theorem discreteRelated {E : Type} (T S : Flat (Isolated E) G)
    (k : Isolated E → G) : Related T S k := by
  intro p
  have e : p = ContinuousMap.const I (p 0) := by
    apply ContinuousMap.ext
    refine propagate (P := fun t => p t = p 0) rfl ?_
    intro x
    have ho : IsOpen ({p x} : Set (Isolated E)) := isOpen_discrete _
    have hn : p ⁻¹' {p x} ∈ 𝓝 x := (ho.preimage p.continuous).mem_nhds rfl
    refine ⟨p ⁻¹' {p x}, hn, ?_⟩
    intro a ha b hb h
    exact (show p b = p x from hb).trans ((show p a = p x from ha).symm.trans h)
  rw [e, T.fixed, S.fixed, one_mul, mul_one]
  rfl

def endA (E : Type) : C(Isolated (E × Bool), Isolated Unit) :=
  ContinuousMap.const _ ⟨()⟩

def endB (E : Type) : C(Isolated (E × Bool), Isolated E) :=
  ⟨fun z => ⟨z.val.1⟩, continuous_of_discreteTopology⟩

abbrev Rose (E : Type) := Tube (endA E) (endB E)

def vtx (E : Type) : Rose E := .l ⟨()⟩

variable {E : Type}

def stalk (e : E) (j : Bool) : C(I, Rose E) :=
  Tube.span (endA E) (endB E) ⟨(e, j)⟩

def halfEdge (e : E) (j : Bool) : Path (vtx E) (Tube.r ⟨e⟩) :=
  ⟨stalk e j, Tube.spanZero _ _ _, Tube.spanOne _ _ _⟩

def edge (e : E) : Path (vtx E) (vtx E) :=
  (halfEdge e false).trans (halfEdge e true).symm

private theorem edgeValue (T : Flat (Rose E) G) (e : E) :
    T.run (edge e).toContinuousMap = T.run (stalk e false) * (T.run (stalk e true))⁻¹ := by
  unfold edge
  rw [T.append, T.reverse]
  rfl

private theorem roseCreate (w : E → G) :
    ∃ T : Flat (Rose E) G, ∀ e : E, T.run (edge e).toContinuousMap = w e := by
  let k (z : Isolated (E × Bool)) := if z.val.2 then (1 : G) else w z.val.1
  obtain ⟨T, _, h⟩ := Tube.create (f := endA E) (g := endB E)
    (trivialFlat (Isolated Unit) G) (trivialFlat (Isolated E) G) k (discreteRelated _ _ _)
  have e (i : E) (j : Bool) : T.run (stalk i j) = k ⟨(i, j)⟩ := h _
  refine ⟨T, ?_⟩
  intro i
  rw [edgeValue, e, e]
  change w i * (1 : G)⁻¹ = w i
  rw [inv_one, mul_one]

private theorem roseCompare (T S : Flat (Rose E) G)
    (h : ∀ e : E, T.run (edge e).toContinuousMap = S.run (edge e).toContinuousMap) :
    ∃ k : Rose E → G, Related T S k ∧ k (vtx E) = 1 := by
  let a : Isolated Unit → G := fun _ => 1
  let b : Isolated E → G := fun z =>
    (T.run (stalk z.val true))⁻¹ * S.run (stalk z.val true)
  have hk (z : Isolated (E × Bool)) :
      T.run (Tube.span (endA E) (endB E) z) * b (endB E z) =
      a (endA E z) * S.run (Tube.span (endA E) (endB E) z) := by
    rcases z with ⟨⟨e, j⟩⟩
    change T.run (stalk e j) * ((T.run (stalk e true))⁻¹ * S.run (stalk e true)) =
      1 * S.run (stalk e j)
    cases j
    · have eq := h e
      rw [edgeValue, edgeValue] at eq
      rw [← mul_assoc, eq]
      group
    · group
  obtain ⟨k, h₁, h₂⟩ := Tube.compare T S a b (discreteRelated _ _ _)
    (discreteRelated _ _ _) hk
  exact ⟨k, h₁, h₂ ⟨()⟩⟩

private theorem roseReach (y : Rose E) : Nonempty (Path (vtx E) y) := by
  cases y with
  | l x =>
    rcases x with ⟨⟨⟩⟩
    exact ⟨Path.refl _⟩
  | r x => exact ⟨halfEdge x.val false⟩
  | m z t h₀ h₁ => exact ⟨Tube.spoke (endA E) (endB E) z t h₀ h₁⟩

/-! Attaching a disk. The boundary circle is a bouquet with one edge.
The attaching map traverses the specified loop on its first half and
stays at the marked point on its second half. -/

abbrev Boundary := Rose Unit

private def traverse {x : X} (p : Path x x) (j : Bool) : C(I, X) :=
  if j then ContinuousMap.const I x else p.toContinuousMap

private def attachFn {x : X} (p : Path x x) : Boundary → X
  | .l _ => x
  | .r _ => x
  | .m z t _ _ => traverse p z.val.2 t

private theorem attachBand {x : X} (p : Path x x) (z : Isolated (Unit × Bool)) (t : I) :
    attachFn p (Tube.band (endA Unit) (endB Unit) (z, t)) = traverse p z.val.2 t := by
  by_cases h₀ : t = 0
  · subst t
    rw [Tube.bandZero]
    change x = traverse p z.val.2 0
    cases z.val.2
    · exact p.source.symm
    · rfl
  by_cases h₁ : t = 1
  · subst t
    rw [Tube.bandOne]
    change x = traverse p z.val.2 1
    cases z.val.2
    · exact p.target.symm
    · rfl
  rw [Tube.bandMid _ _ z t h₀ h₁]
  rfl

def attach {x : X} (p : Path x x) : C(Boundary, X) := by
  refine ⟨attachFn p, ?_⟩
  apply Tube.test
  · exact continuous_const
  · exact continuous_const
  · let d : C(Isolated (Unit × Bool), C(I, X)) :=
      ⟨fun z => traverse p z.val.2, continuous_of_discreteTopology⟩
    have e : (fun z => attachFn p (Tube.band (endA Unit) (endB Unit) z)) =
        ⇑d.uncurry := by
      funext z
      exact attachBand p z.1 z.2
    rw [e]
    exact d.uncurry.continuous

private theorem attachEdge {x : X} (p : Path x x) (T : Flat X G) :
    (T.pull (attach p)).run (edge ()).toContinuousMap = T.run p.toContinuousMap := by
  have e (j : Bool) : (attach p).comp (stalk () j) = traverse p j := by
    apply ContinuousMap.ext
    intro t
    exact attachBand p ⟨((), j)⟩ t
  rw [edgeValue]
  change T.run ((attach p).comp (stalk () false)) *
    (T.run ((attach p).comp (stalk () true)))⁻¹ = _
  rw [e, e]
  change T.run p.toContinuousMap * (T.run (ContinuousMap.const I x))⁻¹ = _
  rw [T.fixed, inv_one, mul_one]

def tip : C(Boundary, Isolated Unit) := ContinuousMap.const _ ⟨()⟩

abbrev Filled {x : X} (p : Path x x) := Tube (attach p) tip

def incl {x : X} (p : Path x x) : C(X, Filled p) := Tube.inL (attach p) tip

private theorem spanEquation {x : X} {p : Path x x} (T : Flat (Filled p) G)
    (q : C(I, Boundary)) :
    (T.pull (incl p)).run ((attach p).comp q) * T.run (Tube.span (attach p) tip (q 1)) =
      T.run (Tube.span (attach p) tip (q 0)) := by
  have h := Tube.spanRelated (f := attach p) (g := tip) T q
  change (T.pull (incl p)).run ((attach p).comp q) * T.run (Tube.span (attach p) tip (q 1)) =
    T.run (Tube.span (attach p) tip (q 0)) * T.run (ContinuousMap.const I (Tube.r ⟨()⟩)) at h
  rw [T.fixed, mul_one] at h
  exact h

private theorem fillKills {x : X} {p : Path x x} (T : Flat (Filled p) G) :
    (T.pull (incl p)).run p.toContinuousMap = 1 := by
  have h := spanEquation T (edge ()).toContinuousMap
  change ((T.pull (incl p)).pull (attach p)).run (edge ()).toContinuousMap *
    T.run (Tube.span (attach p) tip ((edge ()) 1)) =
    T.run (Tube.span (attach p) tip ((edge ()) 0)) at h
  rw [attachEdge, Path.target, Path.source] at h
  exact mul_right_cancel (h.trans (one_mul _).symm)

private theorem fillExtension {x : X} {p : Path x x} (L : Flat X G)
    (h : L.run p.toContinuousMap = 1) :
    ∃ T : Flat (Filled p) G, ∀ q : C(I, X), (T.pull (incl p)).run q = L.run q := by
  let R := trivialFlat (Isolated Unit) G
  have e : ∀ i : Unit, (L.pull (attach p)).run (edge i).toContinuousMap =
      (R.pull tip).run (edge i).toContinuousMap := by
    rintro ⟨⟩
    rw [attachEdge, h]
    rfl
  obtain ⟨k, hk, _⟩ := roseCompare (L.pull (attach p)) (R.pull tip) e
  obtain ⟨T, hT, _⟩ := Tube.create L R k hk
  exact ⟨T, hT⟩

private theorem fillCompare {x : X} {p : Path x x} (T S : Flat (Filled p) G)
    (a : X → G) (ha : Related (T.pull (incl p)) (S.pull (incl p)) a) :
    ∃ k : Filled p → G, Related T S k ∧ ∀ y, k (incl p y) = a y := by
  let z₀ := vtx Unit
  let e (D : Flat (Filled p) G) (z : Boundary) := D.run (Tube.span (attach p) tip z)
  let b : Isolated Unit → G := fun _ => (e T z₀)⁻¹ * (a (attach p z₀) * e S z₀)
  apply Tube.compare T S a b ha (discreteRelated _ _ _)
  intro z
  obtain ⟨q⟩ := roseReach z
  let d := (attach p).comp q.toContinuousMap
  have eq (D : Flat (Filled p) G) : (D.pull (incl p)).run d * e D z = e D z₀ := by
    have h := spanEquation D q.toContinuousMap
    rw [show q.toContinuousMap 1 = z from q.target,
      show q.toContinuousMap 0 = z₀ from q.source] at h
    exact h
  have h := ha d
  rw [show d 0 = attach p z₀ from congrArg (attach p) q.source,
    show d 1 = attach p z from congrArg (attach p) q.target] at h
  have b₀ : e T z₀ * b (tip z) = a (attach p z₀) * e S z₀ := by
    unfold b
    group
  have u : (T.pull (incl p)).run d * (e T z * b (tip z)) =
      (T.pull (incl p)).run d * (a (attach p z) * e S z) := by
    rw [← mul_assoc, eq T, b₀, ← eq S, ← mul_assoc, ← mul_assoc, h]
  exact mul_left_cancel u

private theorem fillReach {x : X} (p : Path x x) (hc : ∀ y : X, Nonempty (Path x y))
    (w : Filled p) : Nonempty (Path (incl p x) w) := by
  cases w with
  | l y =>
    obtain ⟨q⟩ := hc y
    exact ⟨q.map (incl p).continuous⟩
  | r b =>
    rcases b with ⟨⟨⟩⟩
    exact ⟨⟨Tube.span (attach p) tip (vtx Unit), Tube.spanZero _ _ _, Tube.spanOne _ _ _⟩⟩
  | m z t h₀ h₁ =>
    obtain ⟨q⟩ := hc (attach p z)
    exact ⟨(q.map (incl p).continuous).trans (Tube.spoke (attach p) tip z t h₀ h₁)⟩

/-! Passage between transport and the actual topological fundamental group. -/

section Fundamental

open CategoryTheory

abbrev Ar (x y : X) : Type := FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y

/-- Endomorphisms in the fundamental groupoid with the first path traversed first. -/
def PiOne (x : X) : Type := Ar x x

instance (x : X) : Group (PiOne x) where
  one := 𝟙 (FundamentalGroupoid.mk x)
  mul p q := (show Ar x x from p) ≫ (show Ar x x from q)
  inv p := CategoryTheory.inv (show Ar x x from p)
  mul_assoc p q r := Category.assoc (show Ar x x from p) (show Ar x x from q)
    (show Ar x x from r)
  one_mul p := Category.id_comp (show Ar x x from p)
  mul_one p := Category.comp_id (show Ar x x from p)
  inv_mul_cancel p := IsIso.inv_hom_id (show Ar x x from p)

def loop {x : X} (p : Path x x) : PiOne x := Path.Homotopic.Quotient.mk p

private def arrowOf (p : C(I, X)) : Ar (p 0) (p 1) :=
  Path.Homotopic.Quotient.mk (⟨p, rfl, rfl⟩ : Path (p 0) (p 1))

private theorem arrowSquare (h : C(I × I, X)) :
    arrowOf (row h 0) ≫ arrowOf (col h 1) = arrowOf (col h 0) ≫ arrowOf (row h 1) := by
  let H : (col h 0).Homotopy (col h 1) := ⟨h, fun _ => rfl, fun _ => rfl⟩
  have e := Path.Homotopic.map_trans_evalAt H Path.id
  exact (Path.Homotopic.Quotient.eq.mpr e).symm

private theorem via {v a b c : X} (u : Ar v a) (w : Ar v b) (d : Ar v c)
    (p : Ar a b) (q : Ar b c) :
    (u ≫ p ≫ CategoryTheory.inv w) ≫ (w ≫ q ≫ CategoryTheory.inv d) =
    u ≫ (p ≫ q) ≫ CategoryTheory.inv d := by simp

private theorem frameSquare {v a b c d : X}
    (u : Ar v a) (w : Ar v b) (z : Ar v c) (t : Ar v d)
    (p : Ar a b) (q : Ar b d) (r : Ar a c) (s : Ar c d)
    (e : p ≫ q = r ≫ s) :
    (u ≫ p ≫ CategoryTheory.inv w) ≫ (w ≫ q ≫ CategoryTheory.inv t) =
    (u ≫ r ≫ CategoryTheory.inv z) ≫ (z ≫ s ≫ CategoryTheory.inv t) := by
  rw [via u w t p q, via u z t r s, e]

private theorem baseFrame {v : X} (u p : Ar v v)
    (hu : u = 𝟙 (FundamentalGroupoid.mk v)) :
    u ≫ p ≫ CategoryTheory.inv u = p := by
  subst u
  simp

private def principal (v : X) (c : ∀ y : X, Ar v y) : Flat X (PiOne v) where
  run p := c (p 0) ≫ arrowOf p ≫ CategoryTheory.inv (c (p 1))
  fixed y := by
    change c y ≫ 𝟙 (FundamentalGroupoid.mk y) ≫ CategoryTheory.inv (c y) =
      𝟙 (FundamentalGroupoid.mk v)
    simp
  square h := by
    have H := frameSquare (v := v) (a := h (0, 0)) (b := h (1, 0))
      (c := h (0, 1)) (d := h (1, 1))
      (c (h (0, 0))) (c (h (1, 0))) (c (h (0, 1))) (c (h (1, 1)))
      (arrowOf (row h 0)) (arrowOf (col h 1))
      (arrowOf (col h 0)) (arrowOf (row h 1)) (arrowSquare h)
    exact H

private theorem principalExists (v : X) (hc : ∀ y : X, Nonempty (Path v y)) :
    ∃ T : Flat X (PiOne v), ∀ p : Path v v, T.run p.toContinuousMap = loop p := by
  let d : ∀ y : X, Ar v y := fun y => Path.Homotopic.Quotient.mk (Classical.choice (hc y))
  let c : ∀ y : X, Ar v y := fun y => CategoryTheory.inv (d v) ≫ d y
  have e₀ : c v = 𝟙 (FundamentalGroupoid.mk v) := IsIso.inv_hom_id (d v)
  let T := principal v c
  have e (a b : X) (p : Path a b) :
      (show Ar v v from T.run p.toContinuousMap) =
      c a ≫ (show Ar a b from Path.Homotopic.Quotient.mk p) ≫ CategoryTheory.inv (c b) := by
    rcases p with ⟨p, h₀, h₁⟩
    subst a
    subst b
    rfl
  refine ⟨T, ?_⟩
  intro p
  change (show Ar v v from T.run p.toContinuousMap) =
    (show Ar v v from Path.Homotopic.Quotient.mk p)
  exact (e v v p).trans
    (baseFrame (c v) (show Ar v v from Path.Homotopic.Quotient.mk p) e₀)

private theorem loopOnto (v : X) : Function.Surjective (fun p : Path v v => loop p) := by
  intro q
  obtain ⟨p, h⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient v v from q)
  exact ⟨p, h⟩

private theorem runHomotopic (T : Flat X G) {x y : X} {p q : Path x y}
    (h : p.Homotopic q) : T.run p.toContinuousMap = T.run q.toContinuousMap := by
  obtain ⟨H⟩ := h
  let F : C(I × I, X) := ⟨fun z => H z, H.continuous⟩
  have r₀ : row F 0 = ContinuousMap.const I x := by
    apply ContinuousMap.ext
    intro t
    change H (t, 0) = x
    simp
  have r₁ : row F 1 = ContinuousMap.const I y := by
    apply ContinuousMap.ext
    intro t
    change H (t, 1) = y
    simp
  have c₀ : col F 0 = p.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    change H (0, t) = p t
    simp
  have c₁ : col F 1 = q.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    change H (1, t) = q t
    simp
  have e := T.square F
  rw [r₀, r₁, c₀, c₁, T.fixed, T.fixed, one_mul, mul_one] at e
  exact e.symm

private def runClass (T : Flat X G) (v : X) (a : PiOne v) : G :=
  T.run (Classical.choose (loopOnto v a)).toContinuousMap

private theorem runLoop (T : Flat X G) (v : X) (p : Path v v) :
    runClass T v (loop p) = T.run p.toContinuousMap := by
  apply runHomotopic T
  exact Path.Homotopic.Quotient.eq.mp (Classical.choose_spec (loopOnto v (loop p)))

private def evaluate (T : Flat X G) (v : X) : PiOne v →* G where
  toFun := runClass T v
  map_one' := by
    change runClass T v (loop (Path.refl v)) = 1
    rw [runLoop]
    exact T.fixed v
  map_mul' := by
    intro a b
    obtain ⟨p, rfl⟩ := loopOnto v a
    obtain ⟨q, rfl⟩ := loopOnto v b
    change runClass T v (loop (p.trans q)) = runClass T v (loop p) * runClass T v (loop q)
    rw [runLoop, runLoop, runLoop, T.append]

end Fundamental

/-! The positively ordered polygon word. The false and true labels of
block i are its a and b edges. The empty list gives the stationary
attaching loop, so the construction includes genus zero. -/

abbrev Letter (g : ℕ) := Fin g × Bool

def commWord (x y : G) : G := x * y * x⁻¹ * y⁻¹

def relOn {g : ℕ} : List (Fin g) → FreeGroup (Letter g)
  | [] => 1
  | i :: is => commWord (FreeGroup.of (i, false)) (FreeGroup.of (i, true)) * relOn is

def relator (g : ℕ) : FreeGroup (Letter g) := relOn (List.finRange g)

def blockLoop {g : ℕ} (i : Fin g) : Path (vtx (Letter g)) (vtx (Letter g)) :=
  let a := edge (i, false)
  let b := edge (i, true)
  ((a.trans b).trans a.symm).trans b.symm

def boundaryOn {g : ℕ} : List (Fin g) → Path (vtx (Letter g)) (vtx (Letter g))
  | [] => Path.refl _
  | i :: is => (blockLoop i).trans (boundaryOn is)

def boundary (g : ℕ) : Path (vtx (Letter g)) (vtx (Letter g)) :=
  boundaryOn (List.finRange g)

private theorem evalBoundary {g : ℕ} (T : Flat (Rose (Letter g)) G)
    (w : FreeGroup (Letter g) →* G)
    (h : ∀ i : Letter g, T.run (edge i).toContinuousMap = w (FreeGroup.of i)) :
    T.run (boundary g).toContinuousMap = w (relator g) := by
  unfold boundary relator
  generalize List.finRange g = l
  induction l with
  | nil =>
    change T.run (ContinuousMap.const I (vtx (Letter g))) = w 1
    rw [T.fixed, map_one]
  | cons i is ih =>
    simp only [boundaryOn, relOn, blockLoop, commWord, Flat.append, Flat.reverse,
      h, ih, map_mul, map_inv]

/-- The wedge with the cone on its attaching circle glued along the polygon loop. -/
abbrev Surface (g : ℕ) := Filled (boundary g)

def vertex (g : ℕ) : Surface g := incl (boundary g) (vtx (Letter g))

def oriented {g : ℕ} (i : Letter g) : Path (vertex g) (vertex g) :=
  (edge i).map (incl (boundary g)).continuous

def edgeMap (g : ℕ) : FreeGroup (Letter g) →* PiOne (vertex g) :=
  FreeGroup.lift (fun i => loop (oriented i))

@[simp] theorem edgeMapOf (g : ℕ) (i : Letter g) :
    edgeMap g (FreeGroup.of i) = loop (oriented i) := by
  simp [edgeMap]

abbrev normalRelator (g : ℕ) : Subgroup (FreeGroup (Letter g)) :=
  Subgroup.normalClosure ({relator g} : Set (FreeGroup (Letter g)))

private theorem freeExt {D : Type} {f h : FreeGroup D →* G}
    (e : ∀ i, f (FreeGroup.of i) = h (FreeGroup.of i)) : f = h := by
  let u : (D → G) ≃ (FreeGroup D →* G) := FreeGroup.lift
  exact u.symm.injective (funext e)

private theorem universalTrace (g : ℕ) :
    ∃ T : Flat (Surface g) (PiOne (vertex g)),
      ∀ p : Path (vertex g) (vertex g), T.run p.toContinuousMap = loop p :=
  principalExists (vertex g) (fillReach (boundary g) roseReach)

private theorem killRelation (g : ℕ) : edgeMap g (relator g) = 1 := by
  obtain ⟨T, ht⟩ := universalTrace g
  have e (i : Letter g) : (T.pull (incl (boundary g))).run (edge i).toContinuousMap =
      edgeMap g (FreeGroup.of i) := by
    rw [edgeMapOf]
    exact ht (oriented i)
  exact (evalBoundary (T.pull (incl (boundary g))) (edgeMap g) e).symm.trans
    (fillKills (p := boundary g) T)

private theorem uniqueGenerators {g : ℕ} (f h : PiOne (vertex g) →* G)
    (he : ∀ i : Letter g, f (loop (oriented i)) = h (loop (oriented i))) : f = h := by
  obtain ⟨T, ht⟩ := universalTrace g
  have e (i : Letter g) : (T.push f).run (oriented i).toContinuousMap =
      (T.push h).run (oriented i).toContinuousMap := by
    change f (T.run (oriented i).toContinuousMap) = h (T.run (oriented i).toContinuousMap)
    rw [ht]
    exact he i
  obtain ⟨a, ha, ha₀⟩ := roseCompare ((T.push f).pull (incl (boundary g)))
    ((T.push h).pull (incl (boundary g))) e
  obtain ⟨k, hk, hk₀⟩ := fillCompare (p := boundary g) (T.push f) (T.push h) a ha
  have hv : k (vertex g) = 1 := (hk₀ _).trans ha₀
  apply MonoidHom.ext
  intro z
  obtain ⟨p, rfl⟩ := loopOnto (vertex g) z
  have j := hk p.toContinuousMap
  change f (T.run p.toContinuousMap) * k (p 1) = k (p 0) * h (T.run p.toContinuousMap) at j
  rw [ht, p.target, p.source, hv, mul_one, one_mul] at j
  exact j

private theorem extendGenerators {g : ℕ} (w : FreeGroup (Letter g) →* G)
    (hw : w (relator g) = 1) :
    ∃ ψ : PiOne (vertex g) →* G, ∀ x, ψ (edgeMap g x) = w x := by
  obtain ⟨L, hl⟩ := roseCreate (fun i : Letter g => w (FreeGroup.of i))
  have e := (evalBoundary L w hl).trans hw
  obtain ⟨T, hT⟩ := fillExtension (p := boundary g) L e
  let ψ := evaluate T (vertex g)
  have eq : ψ.comp (edgeMap g) = w := by
    apply freeExt
    intro i
    rw [MonoidHom.comp_apply, edgeMapOf]
    change runClass T (vertex g) (loop (oriented i)) = _
    rw [runLoop]
    exact (hT (edge i).toContinuousMap).trans (hl i)
  exact ⟨ψ, fun x => DFunLike.congr_fun eq x⟩

/-- The edge homomorphism is onto and its kernel is precisely the normal
closure of the ordered product of commutators. The final equality specifies
the induced isomorphism on every representative of the quotient. -/
theorem edgePresentation (g : ℕ) :
    (∀ i : Letter g, edgeMap g (FreeGroup.of i) = loop (oriented i)) ∧
    Function.Surjective (edgeMap g) ∧
    (edgeMap g).ker = normalRelator g ∧
    ∃ e : (FreeGroup (Letter g) ⧸ normalRelator g) ≃* PiOne (vertex g),
      ∀ w, e (QuotientGroup.mk' (normalRelator g) w) = edgeMap g w := by
  let q := QuotientGroup.mk' (normalRelator g)
  have kerq : q.ker = normalRelator g := QuotientGroup.ker_mk' _
  have hr : q (relator g) = 1 := by
    change relator g ∈ q.ker
    rw [kerq]
    apply Subgroup.subset_normalClosure
    exact Set.mem_singleton _
  have hn : normalRelator g ≤ (edgeMap g).ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    have e : x = relator g := hx
    subst x
    exact killRelation g
  let f := QuotientGroup.lift (normalRelator g) (edgeMap g) hn
  have fq (w : FreeGroup (Letter g)) : f (q w) = edgeMap g w := rfl
  have onto : Function.Surjective q := by
    intro y
    exact Quotient.inductionOn y (fun w => ⟨w, rfl⟩)
  obtain ⟨ψ, hψ⟩ := extendGenerators q hr
  have comp : f.comp ψ = MonoidHom.id (PiOne (vertex g)) := by
    apply uniqueGenerators
    intro i
    change f (ψ (loop (oriented i))) = loop (oriented i)
    rw [← edgeMapOf g i, hψ, fq]
  have rightInv (x : PiOne (vertex g)) : f (ψ x) = x := DFunLike.congr_fun comp x
  have leftInv : Function.LeftInverse ψ f := by
    intro y
    obtain ⟨w, rfl⟩ := onto y
    rw [fq, hψ]
  have hk : (edgeMap g).ker ≤ normalRelator g := by
    intro w hw
    have hw' : edgeMap g w = 1 := hw
    rw [← kerq]
    change q w = 1
    rw [← hψ, hw', map_one]
  refine ⟨edgeMapOf g, ?_, le_antisymm hk hn, ?_⟩
  · intro x
    obtain ⟨w, hw⟩ := onto (ψ x)
    exact ⟨w, (fq w).symm.trans ((congrArg f hw).trans (rightInv x))⟩
  · let e : (FreeGroup (Letter g) ⧸ normalRelator g) ≃* PiOne (vertex g) :=
      { toFun := f
        invFun := ψ
        left_inv := leftInv
        right_inv := rightInv
        map_mul' := map_mul f }
    exact ⟨e, fq⟩

end

end NzLean.HolomorphicConnections.PolygonEdgePresentation
