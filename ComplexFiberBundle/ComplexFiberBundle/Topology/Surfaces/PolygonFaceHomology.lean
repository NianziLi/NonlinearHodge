import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
Li and Sheng, arXiv:2602.13838v3, proof of Lemma 3.23, source line 1455.
This is the oriented polygon step in the surface presentation.
We use integral cellular homology of the finite geometric fan and its
boundary quotient. The positive triangles have their boundary edges in
the order a, b, a inverse, b inverse in each successive block.
In dimension two the cellular homology group is the kernel of the
boundary on the remaining two-cells, since there are no three-cells.
For the local pairs we construct strong deformation retractions of the
punctured spaces onto the subcomplexes missing the specified point.
-/

namespace NzLean.HolomorphicConnections.PolygonFace

noncomputable section

open scoped BigOperators

abbrev Block (g : ℕ) := Fin (max g 1)
abbrev Side (g : ℕ) := Block g × Fin 4
abbrev Node (g : ℕ) := Option (Side g)

variable {g : ℕ}

def firstBlock (g : ℕ) : Block g := ⟨0, by omega⟩

def advance (b : Block g) : Block g :=
  ⟨if b.val + 1 < max g 1 then b.val + 1 else 0, by split <;> omega⟩

def retreat (b : Block g) : Block g :=
  ⟨if b.val = 0 then max g 1 - 1 else b.val - 1, by
    have hb := b.isLt
    split <;> omega⟩

private theorem retreat_advance (b : Block g) : retreat (advance b) = b := by
  apply Fin.ext
  have hb : b.val < max g 1 := b.isLt
  change (if (advance b).val = 0 then max g 1 - 1 else (advance b).val - 1) = b.val
  by_cases h : b.val + 1 < max g 1
  · have ha : (advance b).val = b.val + 1 := by
      simp only [advance, ite_eq_left h]
    have hn : (advance b).val ≠ 0 := by omega
    rw [ite_eq_right hn]
    omega
  · have ha : (advance b).val = 0 := by
      simp only [advance, ite_eq_right h]
    rw [ite_eq_left ha]
    omega

private theorem advance_retreat (b : Block g) : advance (retreat b) = b := by
  apply Fin.ext
  have hb := b.isLt
  simp only [advance, retreat]
  split_ifs <;> omega

private theorem four_cases (j : Fin 4) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  have hj := j.isLt
  have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

def nextSide (i : Side g) : Side g :=
  match i.2.val with
  | 0 => (i.1, 1)
  | 1 => (i.1, 2)
  | 2 => (i.1, 3)
  | _ => (advance i.1, 0)

def prevSide (i : Side g) : Side g :=
  match i.2.val with
  | 0 => (retreat i.1, 3)
  | 1 => (i.1, 0)
  | 2 => (i.1, 1)
  | _ => (i.1, 2)

private theorem prev_next (i : Side g) : prevSide (nextSide i) = i := by
  rcases i with ⟨b,j⟩
  rcases four_cases j with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact Prod.ext (retreat_advance b) rfl

private theorem next_prev (i : Side g) : nextSide (prevSide i) = i := by
  rcases i with ⟨b,j⟩
  rcases four_cases j with rfl | rfl | rfl | rfl
  · exact Prod.ext (advance_retreat b) rfl
  · rfl
  · rfl
  · rfl

private theorem distinct_neighbors (i : Side g) : nextSide i ≠ prevSide i := by
  intro h
  have e := congrArg (fun s : Side g => s.2) h
  rcases i with ⟨b,j⟩
  rcases four_cases j with rfl | rfl | rfl | rfl
  · exact (by decide : (1 : Fin 4) ≠ 3) e
  · exact (by decide : (2 : Fin 4) ≠ 0) e
  · exact (by decide : (3 : Fin 4) ≠ 1) e
  · exact (by decide : (0 : Fin 4) ≠ 2) e

private theorem next_ne (i : Side g) : nextSide i ≠ i := by
  intro h
  have e := prev_next i
  rw [h] at e
  exact distinct_neighbors i (h.trans e.symm)

private theorem cyclic_coefficients (c : Side g → ℤ)
    (hc : ∀ i, c i = c (prevSide i)) (i j : Side g) : c i = c j := by
  have same (b : Block g) (a : Fin 4) : c (b,a) = c (b,0) := by
    have h1 : c (b,1) = c (b,0) := hc (b,1)
    have h2 : c (b,2) = c (b,1) := hc (b,2)
    have h3 : c (b,3) = c (b,2) := hc (b,3)
    rcases four_cases a with rfl | rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2.trans h1
    · exact h3.trans (h2.trans h1)
  have go : ∀ n : ℕ, ∀ hn : n < max g 1,
      c (⟨n,hn⟩,0) = c (firstBlock g,0) := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have hl : n < max g 1 := by omega
      have hd : retreat (g := g) ⟨n+1,hn⟩ = ⟨n,hl⟩ := by
        apply Fin.ext
        simp [retreat]
      have ht : c (⟨n+1,hn⟩,0) = c (retreat (g := g) ⟨n+1,hn⟩,3) :=
        hc (⟨n+1,hn⟩,0)
      rw [hd] at ht
      exact ht.trans ((same ⟨n,hl⟩ 3).trans (ih hl))
  have toFirst (s : Side g) : c s = c (firstBlock g,0) :=
    (same s.1 s.2).trans (go s.1.val s.1.isLt)
  exact (toFirst i).trans (toFirst j).symm

/- The vertex none is the centre. Triangle i has ordered vertices
   (none, some i, some (nextSide i)). Its positive outer edge runs
   from i to nextSide i. The geometric disk is the simplicial cone
   on this cyclic polygon, including a four-sided disk in genus zero. -/

def triangle (i : Side g) (x : Node g → ℝ) : Prop :=
  ∀ j : Side g, j ≠ i → j ≠ nextSide i → x (some j) = 0

def spoke (i : Side g) (x : Node g → ℝ) : Prop :=
  ∀ j : Side g, j ≠ i → x (some j) = 0

abbrev Disk (g : ℕ) :=
  {x : Node g → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i : Node g, x i) = 1 ∧
    ∃ i : Side g, triangle i x}

abbrev Boundary (g : ℕ) := {x : Disk g // x.1 none = 0}
abbrev Inside (g : ℕ) := {x : Disk g // x.1 none ≠ 0}

def basisPoint (u : Node g) : Disk g :=
  ⟨fun i => if i = u then 1 else 0, by
    refine ⟨?_,?_,?_⟩
    · intro i
      by_cases h : i = u <;> simp [h]
    · simp
    · cases u with
      | none =>
        refine ⟨(firstBlock g,0),?_⟩
        intro j _ _
        simp
      | some k =>
        refine ⟨k,?_⟩
        intro j hj _
        simp [hj]⟩

def centre (g : ℕ) : Disk g := basisPoint (g := g) none

def corner (i : Side g) : Boundary g :=
  ⟨basisPoint (some i),by simp [basisPoint]⟩

private theorem centre_spoke (i : Side g) : spoke i (centre g).1 := by
  intro j _
  simp [centre,basisPoint]

private theorem corner_spoke (i : Side g) : spoke i (corner i).1.1 := by
  intro j hj
  simp [corner,basisPoint,hj]

private theorem corner_one (i : Side g) : (corner i).1.1 (some i) = 1 := by
  simp [corner,basisPoint]

private theorem coord_cont (i : Node g) :
    Continuous (fun x : Disk g => x.1 i) := by
  have h : Continuous (fun x : Node g → ℝ => x i) := continuous_apply i
  exact h.comp continuous_subtype_val

inductive Model where
  | disk
  | polygon

/-- The two values of Bool distinguish the a and b circles. -/
def Edge (g : ℕ) : Model → Type
  | .disk => Side g
  | .polygon => Fin g × Bool

def familyOf (a : Fin 4) : Bool :=
  match a.val with
  | 0 => false
  | 1 => true
  | 2 => false
  | _ => true

def backwards (a : Fin 4) : Bool :=
  match a.val with
  | 0 => false
  | 1 => false
  | _ => true

/-- A missing letter collapses the edge. This happens throughout genus zero. -/
def letter (i : Side g) : (m : Model) → Option (Edge g m × Bool)
  | .disk => some (i, false)
  | .polygon =>
    if h : i.1.val < g then
      some ((⟨i.1.val,h⟩, familyOf i.2), backwards i.2)
    else none

theorem block_letters (b : Block g) (h : b.val < g) :
    letter (b,0) .polygon = some (((⟨b.val,h⟩ : Fin g),false),false) ∧
    letter (b,1) .polygon = some (((⟨b.val,h⟩ : Fin g),true),false) ∧
    letter (b,2) .polygon = some (((⟨b.val,h⟩ : Fin g),false),true) ∧
    letter (b,3) .polygon = some (((⟨b.val,h⟩ : Fin g),true),true) := by
  have atSide (j : Fin 4) : letter (b,j) .polygon =
      some (((⟨b.val,h⟩ : Fin g),familyOf j),backwards j) := by
    simp only [letter,dite_eq_left h]
    rfl
  exact ⟨atSide 0,atSide 1,atSide 2,atSide 3⟩

def edgeParameter (i : Side g) (rev : Bool) (x : Boundary g) : ℝ :=
  if rev = true then x.1.1 (some i) else x.1.1 (some (nextSide i))

/-- The boundary identifications join all corners and identify points of
    paired sides at equal oriented edge parameters. -/
def seam (x y : Boundary g) : Prop :=
  g = 0 ∨
  ((∃ i : Side g, spoke i x.1.1) ∧ (∃ j : Side g, spoke j y.1.1)) ∨
  ∃ i j : Side g, ∃ e : Edge g .polygon, ∃ a b : Bool,
    triangle i x.1.1 ∧ triangle j y.1.1 ∧
    letter i .polygon = some (e,a) ∧ letter j .polygon = some (e,b) ∧
    edgeParameter i a x = edgeParameter j b y

/-- The outer graph of the disk or the bouquet obtained by gluing its sides. -/
def Rim (g : ℕ) : Model → Type
  | .disk => Boundary g
  | .polygon => Quot (@seam g)

def attach (g : ℕ) : (m : Model) → Boundary g → Rim g m
  | .disk => id
  | .polygon => Quot.mk (@seam g)

def vertex (g : ℕ) : Rim g .polygon :=
  attach g .polygon (corner (firstBlock g,0))

theorem attach_corner (i : Side g) : attach g .polygon (corner i) = vertex g := by
  let j : Side g := (firstBlock g,0)
  exact Quot.sound (show seam (corner i) (corner j) from
    Or.inr (Or.inl ⟨⟨i,corner_spoke i⟩,⟨j,corner_spoke j⟩⟩))

theorem attach_zero (x y : Boundary 0) :
    attach 0 .polygon x = attach 0 .polygon y :=
  Quot.sound (show seam x y from Or.inl rfl)

private theorem attach_surjective (g : ℕ) (m : Model) :
    Function.Surjective (attach g m) := by
  cases m with
  | disk => exact fun y => ⟨y,rfl⟩
  | polygon =>
    change ∀ y : Quot (@seam g), ∃ x, Quot.mk (@seam g) x = y
    intro y
    induction y using Quot.inductionOn with
    | _ x => exact ⟨x,rfl⟩

/-- Normal forms for the adjunction space with its quotient topology. -/
inductive Space (g : ℕ) (m : Model) where
  | rim : Rim g m → Space g m
  | face : Inside g → Space g m

def chart (m : Model) (x : Disk g) : Space g m :=
  if h : x.1 none = 0 then .rim (attach g m ⟨x,h⟩) else .face ⟨x,h⟩

instance realizationTopology (g : ℕ) (m : Model) : TopologicalSpace (Space g m) :=
  TopologicalSpace.coinduced (chart (g := g) m) inferInstance

def skeleton (g : ℕ) (m : Model) : Set (Space g m) := Set.range (@Space.rim g m)

def q (g : ℕ) : Space g .disk → Space g .polygon
  | .rim x => .rim (attach g .polygon x)
  | .face p => .face p

theorem chart_inside (m : Model) (p : Inside g) :
    chart m p.1 = .face p := dite_eq_right p.2

theorem chart_eq_face (m : Model) (x : Disk g) (p : Inside g) :
    chart m x = .face p ↔ x = p.1 := by
  constructor
  · intro h
    unfold chart at h
    split at h
    · cases h
    · exact congrArg Subtype.val (Space.face.inj h)
  · intro h
    rw [h]
    exact chart_inside m p

private theorem chart_rim (m : Model) (x : Disk g) :
    chart m x ∈ skeleton g m ↔ x.1 none = 0 := by
  by_cases h : x.1 none = 0
  · have e : chart m x = .rim (attach g m ⟨x,h⟩) := dite_eq_left h
    rw [e]
    exact ⟨fun _ => h,fun _ => ⟨attach g m ⟨x,h⟩,rfl⟩⟩
  · have e : chart m x = .face ⟨x,h⟩ := dite_eq_right h
    rw [e]
    constructor
    · rintro ⟨b,hb⟩
      cases hb
    · exact fun hz => (h hz).elim

theorem chart_surjective (g : ℕ) (m : Model) :
    Function.Surjective (chart (g := g) m) := by
  intro y
  cases y with
  | face p => exact ⟨p.1, chart_inside m p⟩
  | rim b =>
    obtain ⟨x,hx⟩ := attach_surjective g m b
    refine ⟨x.1,?_⟩
    unfold chart
    rw [dite_eq_left x.2]
    exact congrArg (@Space.rim g m) hx

def diskCoordinate : Space g .disk → Disk g
  | .rim b => (show Boundary g from b).1
  | .face p => p.1

theorem disk_chart_bijective (g : ℕ) :
    Function.Bijective (chart (g := g) .disk) := by
  have h (x : Disk g) : diskCoordinate (chart .disk x) = x := by
    unfold chart
    split <;> rfl
  refine ⟨?_,chart_surjective g .disk⟩
  intro x y e
  exact (h x).symm.trans ((congrArg diskCoordinate e).trans (h y))

theorem chart_continuous (g : ℕ) (m : Model) :
    Continuous (chart (g := g) m) := by
  apply continuous_def.mpr
  exact fun _ h => h

theorem q_chart (x : Disk g) : q g (chart .disk x) = chart .polygon x := by
  by_cases h : x.1 none = 0 <;> simp [chart, h, q, attach]

theorem q_continuous (g : ℕ) : Continuous (q g) := by
  apply continuous_def.mpr
  intro U hU
  change IsOpen (chart .disk ⁻¹' (q g ⁻¹' U))
  have e : chart .disk ⁻¹' (q g ⁻¹' U) = chart .polygon ⁻¹' U := by
    apply Set.ext
    intro x
    change q g (chart .disk x) ∈ U ↔ chart .polygon x ∈ U
    rw [q_chart]
  rw [e]
  exact hU

theorem q_skeleton (g : ℕ) :
    Set.MapsTo (q g) (skeleton g .disk) (skeleton g .polygon) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨attach g .polygon x,rfl⟩

theorem q_face (p : Inside g) : q g (.face p) = .face p := rfl

theorem q_preimage_face (p : Inside g) (y : Space g .disk) :
    q g y = .face p ↔ y = .face p := by
  obtain ⟨x,rfl⟩ := chart_surjective g .disk y
  rw [q_chart,chart_eq_face .polygon,chart_eq_face .disk]

private theorem open_val_image {Z : Type} [TopologicalSpace Z] {s : Set Z}
    (hs : IsOpen s) {U : Set s} (hU : IsOpen U) :
    IsOpen ((Subtype.val : s → Z) '' U) := by
  change ∃ V : Set Z, IsOpen V ∧ (Subtype.val : s → Z) ⁻¹' V = U at hU
  obtain ⟨V,hV,he⟩ := hU
  have e : (Subtype.val : s → Z) '' U = s ∩ V := by
    rw [← he]
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,hy,rfl⟩
  rw [e]
  exact hs.inter hV

/-- Both open faces have the same open coordinate chart, on which q is
    the identity. This gives the interior homeomorphism. -/
theorem face_chart (g : ℕ) (m : Model) :
    Continuous (@Space.face g m) ∧ Function.Injective (@Space.face g m) ∧
      IsOpenMap (@Space.face g m) := by
  refine ⟨?_,fun _ _ h => Space.face.inj h,?_⟩
  · have e : (@Space.face g m) = (fun p : Inside g => chart m p.1) :=
      funext fun p => (chart_inside m p).symm
    rw [e]
    exact (chart_continuous g m).comp continuous_subtype_val
  · intro U hU
    change IsOpen (chart m ⁻¹' ((@Space.face g m) '' U))
    have e : chart m ⁻¹' ((@Space.face g m) '' U) =
        (Subtype.val : Inside g → Disk g) '' U := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨p,hp,he⟩
        exact ⟨p,hp,((chart_eq_face m x p).mp he.symm).symm⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p,hp,(chart_inside m p).symm⟩
    rw [e]
    refine open_val_image (s := {x : Disk g | x.1 none ≠ 0}) ?_ hU
    exact (show IsClosed ({0} : Set ℝ) from isClosed_singleton).isOpen_compl.preimage
      (coord_cont (g := g) none)

abbrev Time := Set.Icc (0 : ℝ) 1

def timeZero : Time := ⟨0,le_rfl,zero_le_one⟩
def timeOne : Time := ⟨1,zero_le_one,le_rfl⟩

def reverseTime (t : Time) : Time :=
  ⟨1 - t.1,sub_nonneg.mpr t.2.2,sub_le_self 1 t.2.1⟩

/-- The affine parametrization of the positively traversed polygon side. -/
def alongSide (i : Side g) (t : Time) (k : Node g) : ℝ :=
  (1 - t.1) * (corner i).1.1 k + t.1 * (corner (nextSide i)).1.1 k

private theorem along_triangle (i : Side g) (t : Time) : triangle i (alongSide i t) := by
  intro j hj hk
  simp only [alongSide,corner_spoke i j hj,corner_spoke (nextSide i) j hk,
    mul_zero,add_zero]

def sidePoint (i : Side g) (t : Time) : Boundary g :=
  ⟨⟨alongSide i t,by
    refine ⟨?_,?_,i,along_triangle i t⟩
    · intro k
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) ((corner i).1.2.1 k))
        (mul_nonneg t.2.1 ((corner (nextSide i)).1.2.1 k))
    · simp only [alongSide,Finset.sum_add_distrib,← Finset.mul_sum,
        (corner i).1.2.2.1,(corner (nextSide i)).1.2.2.1,mul_one,sub_add_cancel]⟩,by
    change alongSide i t none = 0
    simp only [alongSide,(corner i).2,(corner (nextSide i)).2,mul_zero,add_zero]⟩

def followSide (i : Side g) (t : Time) : Space g .polygon :=
  q g (chart .disk (sidePoint i t).1)

private theorem followSide_rim (i : Side g) (t : Time) :
    followSide i t = .rim (attach g .polygon (sidePoint i t)) := by
  unfold followSide
  rw [q_chart]
  exact dite_eq_left (sidePoint i t).2

theorem followSide_continuous (i : Side g) : Continuous (followSide i) := by
  have h : Continuous (fun t : Time => alongSide i t) := by
    apply continuous_pi
    intro k
    have ht : Continuous (fun t : Time => t.1) := continuous_subtype_val
    have hc (r : ℝ) : Continuous (fun _ : Time => r) := continuous_const
    exact (((hc 1).sub ht).mul (hc ((corner i).1.1 k))).add
      (ht.mul (hc ((corner (nextSide i)).1.1 k)))
  have hs : Continuous (fun t : Time => (sidePoint i t).1) :=
    h.subtype_mk (fun t => (sidePoint i t).1.2)
  exact (q_continuous g).comp ((chart_continuous g .disk).comp hs)

theorem followSide_loop (i : Side g) :
    Continuous (followSide i) ∧ Set.range (followSide i) ⊆ skeleton g .polygon ∧
    followSide i timeZero = .rim (vertex g) ∧
    followSide i timeOne = .rim (vertex g) := by
  have hs : sidePoint i timeZero = corner i := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change alongSide i timeZero k = (corner i).1.1 k
    simp [alongSide,timeZero]
  have ht : sidePoint i timeOne = corner (nextSide i) := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change alongSide i timeOne k = (corner (nextSide i)).1.1 k
    simp [alongSide,timeOne]
  refine ⟨followSide_continuous i,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨attach g .polygon (sidePoint i t),(followSide_rim i t).symm⟩
  · rw [followSide_rim,hs,attach_corner]
  · rw [followSide_rim,ht,attach_corner]

private theorem pairedSides (i j : Side g) (e : Edge g .polygon)
    (hi : letter i .polygon = some (e,false))
    (hj : letter j .polygon = some (e,true)) (t : Time) :
    followSide i t = followSide j (reverseTime t) := by
  have h1 : edgeParameter i false (sidePoint i t) = t.1 := by
    change alongSide i t (some (nextSide i)) = t.1
    simp only [alongSide,corner_spoke i (nextSide i) (next_ne i),corner_one,
      mul_zero,mul_one,zero_add]
  have h2 : edgeParameter j true (sidePoint j (reverseTime t)) =
      1 - (reverseTime t).1 := by
    change alongSide j (reverseTime t) (some j) = 1 - (reverseTime t).1
    simp only [alongSide,corner_one,corner_spoke (nextSide j) j (Ne.symm (next_ne j)),
      mul_one,mul_zero,add_zero]
  have hs : seam (sidePoint i t) (sidePoint j (reverseTime t)) := by
    refine Or.inr (Or.inr ⟨i,j,e,false,true,along_triangle i t,
      along_triangle j (reverseTime t),hi,hj,?_⟩)
    rw [h1,h2]
    change t.1 = 1 - (1 - t.1)
    linarith
  rw [followSide_rim,followSide_rim]
  exact congrArg (@Space.rim g .polygon) (Quot.sound hs)

/-- The third and fourth sides retrace the first and second respectively. -/
theorem attaching_sides (b : Block g) (h : 0 < g) (t : Time) :
    followSide (b,0) t = followSide (b,2) (reverseTime t) ∧
    followSide (b,1) t = followSide (b,3) (reverseTime t) := by
  have hb : b.val < g := by
    have ht := b.isLt
    omega
  obtain ⟨h0,h1,h2,h3⟩ := block_letters b hb
  exact ⟨pairedSides (b,0) (b,2) _ h0 h2 t,pairedSides (b,1) (b,3) _ h1 h3 t⟩

theorem attaching_sides_zero (i : Side 0) (t : Time) :
    followSide i t = .rim (vertex 0) := by
  rw [followSide_rim]
  exact congrArg (@Space.rim 0 .polygon)
    (attach_zero (sidePoint i t) (corner (firstBlock 0,0)))

/- A closed cell belongs to the deleted subcomplex if its support omits
   a nonzero barycentric coordinate of p. The whole outer graph is deleted.
   We prove that this subcomplex is a strong deformation retract of the
   complement of p, giving the relative cellular model of local homology. -/

def misses (p : Inside g) (x : Disk g) : Prop :=
  ∃ i : Node g, p.1.1 i ≠ 0 ∧ x.1 i = 0

def omitted (m : Model) (p : Inside g) : Space g m → Prop
  | .rim _ => True
  | .face x => misses p x.1

def costar (m : Model) (p : Inside g) : Set (Space g m) :=
  {y : Space g m | omitted m p y}

private theorem costar_chart (m : Model) (p : Inside g) (x : Disk g) :
    chart m x ∈ costar m p ↔ misses p x := by
  by_cases h : x.1 none = 0
  · have e : chart m x = .rim (attach g m ⟨x,h⟩) := dite_eq_left h
    rw [e]
    exact ⟨fun _ => ⟨none,p.2,h⟩,fun _ => trivial⟩
  · have e : chart m x = .face ⟨x,h⟩ := dite_eq_right h
    rw [e]
    exact Iff.rfl

theorem costar_cells (m : Model) (p : Inside g) (x : Disk g) :
    chart m x ∈ costar m p ↔ x.1 none = 0 ∨
      (∃ i, triangle i x.1 ∧ ¬triangle i p.1.1) ∨
      (∃ i, spoke i x.1 ∧ ¬spoke i p.1.1) := by
  rw [costar_chart]
  constructor
  · rintro ⟨v,hv,hx⟩
    cases v with
    | none => exact Or.inl hx
    | some j =>
      obtain ⟨i,hi⟩ := x.2.2.2
      right
      by_cases hji : j = i
      · subst j
        refine Or.inr ⟨nextSide i,?_,?_⟩
        · intro k hk
          by_cases hki : k = i
          · subst k; exact hx
          exact hi k hki hk
        · exact fun h => hv (h i (Ne.symm (next_ne i)))
      by_cases hjn : j = nextSide i
      · subst j
        refine Or.inr ⟨i,?_,?_⟩
        · intro k hk
          by_cases hkn : k = nextSide i
          · subst k; exact hx
          exact hi k hk hkn
        · exact fun h => hv (h (nextSide i) (next_ne i))
      exact Or.inl ⟨i,hi,fun h => hv (h j hji hjn)⟩
  · rintro (h | ⟨i,hi,hp⟩ | ⟨i,hi,hp⟩)
    · exact ⟨none,p.2,h⟩
    · by_contra hn
      apply hp
      intro j hj hk
      by_contra he
      exact hn ⟨some j,he,hi j hj hk⟩
    · by_contra hn
      apply hp
      intro j hj
      by_contra he
      exact hn ⟨some j,he,hi j hj⟩

private theorem finite_minimum {Z J : Type} [TopologicalSpace Z]
    (s : Finset J) (f : J → Z → ℝ) (hf : ∀ i, Continuous (f i))
    (hs : s.Nonempty) :
    ∃ m : Z → ℝ, Continuous m ∧ ∀ z,
      (∃ i ∈ s, m z = f i z) ∧ ∀ i ∈ s, m z ≤ f i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i,hi⟩ := hs
    simp at hi
  | @insert a s ha ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨m,hm,hm'⟩ := ih hne
      refine ⟨fun z => min (f a z) (m z), (hf a).min hm, fun z => ?_⟩
      obtain ⟨⟨i,hi,he⟩,hl⟩ := hm' z
      constructor
      · rcases le_total (f a z) (m z) with h | h
        · exact ⟨a,Finset.mem_insert.mpr (Or.inl rfl),min_eq_left h⟩
        · exact ⟨i,Finset.mem_insert.mpr (Or.inr hi),(min_eq_right h).trans he⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · subst j; exact min_le_left _ _
        · exact (min_le_right _ _).trans (hl j h)
    · refine ⟨f a,hf a,fun z => ⟨⟨a,Finset.mem_insert.mpr (Or.inl rfl),rfl⟩,?_⟩⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i; exact le_rfl
      · exact (hne ⟨i,h⟩).elim

/-- The largest amount of p that can be subtracted coordinatewise. -/
def Fits (p : Inside g) (m : Disk g → ℝ) : Prop :=
  ∀ x, 0 ≤ m x ∧ (∀ i, m x * p.1.1 i ≤ x.1 i) ∧
    ∃ i, p.1.1 i ≠ 0 ∧ m x * p.1.1 i = x.1 i

private theorem exists_scale (p : Inside g) :
    ∃ m : Disk g → ℝ, Continuous m ∧ Fits p m := by
  classical
  let s : Finset (Node g) := Finset.univ.filter fun i => p.1.1 i ≠ 0
  have hs : s.Nonempty :=
    ⟨none,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.2⟩⟩
  have hcont (i : Node g) : Continuous (fun x : Disk g => x.1 i / p.1.1 i) := by
    simp only [div_eq_mul_inv]
    exact (coord_cont i).mul continuous_const
  obtain ⟨m,hm,hmin⟩ := finite_minimum s
    (fun i (x : Disk g) => x.1 i / p.1.1 i) hcont hs
  refine ⟨m,hm,fun x => ?_⟩
  obtain ⟨⟨i,hi,he⟩,hl⟩ := hmin x
  have hpi : p.1.1 i ≠ 0 := (Finset.mem_filter.mp hi).2
  refine ⟨?_,?_,⟨i,hpi,(eq_div_iff hpi).mp he⟩⟩
  · rw [he]
    exact div_nonneg (x.2.1 i) (p.1.2.1 i)
  · intro j
    by_cases hj : p.1.1 j = 0
    · rw [hj,mul_zero]
      exact x.2.1 j
    have hpj : 0 < p.1.1 j := lt_of_le_of_ne (p.1.2.1 j) (Ne.symm hj)
    exact (le_div_iff₀ hpj).mp (hl j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))

abbrev RawPunct (p : Inside g) := {x : Disk g // x ≠ p.1}

private theorem scale_lt_one (p : Inside g) {m : Disk g → ℝ}
    (hm : Fits p m) (z : RawPunct p) : m z.1 < 1 := by
  by_contra hn
  have h1 : 1 ≤ m z.1 := le_of_not_gt hn
  have hle (i : Node g) : p.1.1 i ≤ z.1.1 i := by
    have h := mul_le_mul_of_nonneg_right h1 (p.1.2.1 i)
    rw [one_mul] at h
    exact h.trans ((hm z.1).2.1 i)
  have hex : ∃ i, p.1.1 i < z.1.1 i := by
    by_contra h
    apply z.2
    apply Subtype.ext
    funext i
    exact le_antisymm (le_of_not_gt (fun hi => h ⟨i,hi⟩)) (hle i)
  obtain ⟨i,hi⟩ := hex
  have hsum : (∑ j : Node g, p.1.1 j) < ∑ j : Node g, z.1.1 j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ _,hi⟩
  rw [p.1.2.2.1,z.1.2.2.1] at hsum
  exact lt_irrefl _ hsum

private theorem scale_zero (p : Inside g) {m : Disk g → ℝ}
    (hm : Fits p m) (x : Disk g) (hx : misses p x) : m x = 0 := by
  obtain ⟨i,hi,hz⟩ := hx
  have h := (hm x).2.1 i
  rw [hz] at h
  apply le_antisymm _ (hm x).1
  by_contra hn
  have hp : 0 < p.1.1 i := lt_of_le_of_ne (p.1.2.1 i) (Ne.symm hi)
  exact (not_lt_of_ge h) (mul_pos (lt_of_not_ge hn) hp)

def amount (p : Inside g) (m : Disk g → ℝ) (z : RawPunct p × Time) : ℝ :=
  z.2.1 * m z.1.1

private theorem amount_spec (p : Inside g) {m : Disk g → ℝ} (hm : Fits p m)
    (z : RawPunct p × Time) :
    0 ≤ amount p m z ∧ amount p m z < 1 ∧
    ∀ i, amount p m z * p.1.1 i ≤ z.1.1.1 i := by
  have ha : amount p m z ≤ m z.1.1 := by
    have h := mul_le_mul_of_nonneg_right z.2.2.2 (hm z.1.1).1
    simpa only [amount,one_mul] using h
  refine ⟨mul_nonneg z.2.2.1 (hm z.1.1).1,
    lt_of_le_of_lt ha (scale_lt_one p hm z.1),?_⟩
  intro i
  exact (mul_le_mul_of_nonneg_right ha (p.1.2.1 i)).trans ((hm z.1.1).2.1 i)

/-- Radial projection away from p, stopped at the first missing coordinate. -/
def push (p : Inside g) {m : Disk g → ℝ} (hm : Fits p m)
    (z : RawPunct p × Time) : Disk g :=
  ⟨fun i => (z.1.1.1 i - amount p m z * p.1.1 i) / (1 - amount p m z), by
    obtain ⟨ha,hb,hc⟩ := amount_spec p hm z
    refine ⟨?_,?_,?_⟩
    · intro i
      exact div_nonneg (sub_nonneg.mpr (hc i)) (sub_nonneg.mpr hb.le)
    · simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, z.1.1.2.2.1, p.1.2.2.1, mul_one]
      exact mul_inv_cancel₀ (sub_pos.mpr hb).ne'
    · obtain ⟨i,hi⟩ := z.1.1.2.2.2
      refine ⟨i,?_⟩
      intro j hj hk
      have h0 := hi j hj hk
      have ht := hc (some j)
      rw [h0] at ht
      have he := le_antisymm ht (mul_nonneg ha (p.1.2.1 (some j)))
      change (z.1.1.1 (some j) - amount p m z * p.1.1 (some j)) /
        (1 - amount p m z) = 0
      rw [h0,he,sub_zero,zero_div]⟩

private theorem push_avoids (p : Inside g) {m : Disk g → ℝ} (hm : Fits p m)
    (z : RawPunct p × Time) : push p hm z ≠ p.1 := by
  intro he
  apply z.1.2
  apply Subtype.ext
  funext i
  have hi : (z.1.1.1 i - amount p m z * p.1.1 i) / (1 - amount p m z) = p.1.1 i :=
    congrArg (fun x : Disk g => x.1 i) he
  have eq := (div_eq_iff (sub_pos.mpr (amount_spec p hm z).2.1).ne').mp hi
  rw [mul_sub, mul_one, mul_comm (p.1.1 i) (amount p m z)] at eq
  linarith only [eq]

private theorem push_zero (p : Inside g) {m : Disk g → ℝ} (hm : Fits p m)
    (z : RawPunct p × Time) (h : amount p m z = 0) : push p hm z = z.1.1 := by
  apply Subtype.ext
  funext i
  change (z.1.1.1 i - amount p m z * p.1.1 i) / (1 - amount p m z) = z.1.1.1 i
  simp [h]

private theorem push_continuous (p : Inside g) {m : Disk g → ℝ}
    (hm : Fits p m) (hmc : Continuous m) : Continuous (push p hm) := by
  have hx : Continuous (fun z : RawPunct p × Time => z.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun z : RawPunct p × Time => z.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have ha : Continuous (amount p m) := ht.mul (hmc.comp hx)
  have hv : Continuous (fun z : RawPunct p × Time => (push p hm z).1) := by
    apply continuous_pi
    intro i
    have hi : Continuous (fun _ : RawPunct p × Time => p.1.1 i) := continuous_const
    have h1 : Continuous (fun _ : RawPunct p × Time => (1 : ℝ)) := continuous_const
    exact (((coord_cont i).comp hx).sub (ha.mul hi)).div (h1.sub ha)
      (fun z => (sub_pos.mpr (amount_spec p hm z).2.1).ne')
  exact hv.subtype_mk (fun z => (push p hm z).2)

private theorem raw_contraction (p : Inside g) :
    ∃ H : ContinuousMap (RawPunct p × Time) (Disk g),
      (∀ z t, H (z,t) ≠ p.1) ∧
      (∀ z, H (z,timeZero) = z.1) ∧
      (∀ z, misses p (H (z,timeOne))) ∧
      (∀ z, misses p z.1 → ∀ t, H (z,t) = z.1) := by
  obtain ⟨m,hmc,hm⟩ := exists_scale p
  refine ⟨⟨push p hm,push_continuous p hm hmc⟩,?_,?_,?_,?_⟩
  · exact fun z t => push_avoids p hm (z,t)
  · exact fun z => push_zero p hm (z,timeZero) (zero_mul _)
  · intro z
    obtain ⟨i,hi,he⟩ := (hm z.1).2.2
    refine ⟨i,hi,?_⟩
    change (z.1.1 i - (1 * m z.1) * p.1.1 i) / (1 - 1 * m z.1) = 0
    rw [one_mul,he,sub_self,zero_div]
  · intro z hz t
    apply push_zero p hm
    unfold amount
    rw [scale_zero p hm z.1 hz,mul_zero]

abbrev Punct (m : Model) (p : Inside g) := {y : Space g m // y ≠ .face p}

def punctChart (m : Model) (p : Inside g) (x : RawPunct p) : Punct m p :=
  ⟨chart m x.1,fun h => x.2 ((chart_eq_face m x.1 p).mp h)⟩

private theorem punct_surjective (m : Model) (p : Inside g) :
    Function.Surjective (punctChart m p) := by
  intro y
  obtain ⟨x,hx⟩ := chart_surjective g m y.1
  have hn : x ≠ p.1 := fun h => y.2 (hx.symm.trans ((chart_eq_face m x p).mpr h))
  exact ⟨⟨x,hn⟩,Subtype.ext hx⟩

private theorem descend_continuous {Z : Type} [TopologicalSpace Z]
    (m : Model) (p : Inside g) (f : Punct m p → Z)
    (hf : Continuous (f ∘ punctChart m p)) : Continuous f := by
  apply continuous_def.mpr
  intro U hU
  let W := f ⁻¹' U
  let S := (Subtype.val : Punct m p → Space g m) '' W
  have he : chart m ⁻¹' S =
      (Subtype.val : RawPunct p → Disk g) '' (punctChart m p ⁻¹' W) := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y,hy,hyx⟩
      have hn : x ≠ p.1 := fun h => y.2 (hyx.trans ((chart_eq_face m x p).mpr h))
      refine ⟨⟨x,hn⟩,?_,rfl⟩
      have h : punctChart m p ⟨x,hn⟩ = y := Subtype.ext hyx.symm
      change punctChart m p ⟨x,hn⟩ ∈ W
      rw [h]
      exact hy
    · rintro ⟨z,hz,rfl⟩
      exact ⟨punctChart m p z,hz,rfl⟩
  have hs : IsOpen S := by
    change IsOpen (chart m ⁻¹' S)
    rw [he]
    have hw : IsOpen (punctChart m p ⁻¹' W) := continuous_def.mp hf U hU
    exact open_val_image (s := {x : Disk g | x ≠ p.1})
      (show IsClosed ({p.1} : Set (Disk g)) from isClosed_singleton).isOpen_compl hw
  change ∃ V : Set (Space g m), IsOpen V ∧
    (Subtype.val : Punct m p → Space g m) ⁻¹' V = W
  refine ⟨S,hs,?_⟩
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z,hz,he'⟩
    have hzy : z = y := Subtype.ext he'
    rw [← hzy]
    exact hz
  · intro hy
    exact ⟨y,hy,rfl⟩

private def descendCurve (m : Model) (p : Inside g)
    (A : ContinuousMap (RawPunct p × Time) (Space g m)) :
    (y : Space g m) → y ≠ .face p → ContinuousMap Time (Space g m)
  | .rim b, _ => ContinuousMap.const Time (.rim b)
  | .face x, h => A.curry ⟨x.1,fun e =>
      h (congrArg (@Space.face g m) (Subtype.ext e))⟩

/-- A strong deformation retraction of the punctured space onto the
    subcomplex of cells missing p, written with its ambient codomain. -/
def PunctureModel (m : Model) (p : Inside g) : Prop :=
  Space.face p ∉ costar m p ∧
  ∃ H : ContinuousMap (Punct m p × Time) (Space g m),
    (∀ z t, H (z,t) ≠ .face p) ∧
    (∀ z, H (z,timeZero) = z.1) ∧
    (∀ z, H (z,timeOne) ∈ costar m p) ∧
    (∀ z, z.1 ∈ costar m p → ∀ t, H (z,t) = z.1)

theorem puncture_model (m : Model) (p : Inside g) : PunctureModel m p := by
  obtain ⟨H,havoid,h0,h1,hfix⟩ := raw_contraction p
  let Q : ContinuousMap (Disk g) (Space g m) := ⟨chart m,chart_continuous g m⟩
  let A : ContinuousMap (RawPunct p × Time) (Space g m) := Q.comp H
  let d : Punct m p → ContinuousMap Time (Space g m) :=
    fun y => descendCurve m p A y.1 y.2
  have hdv (z : RawPunct p) (t : Time) :
      d (punctChart m p z) t = chart m (H (z,t)) := by
    by_cases hz : z.1.1 none = 0
    · let b := attach g m ⟨z.1,hz⟩
      let w : Punct m p := ⟨.rim b,by intro h; cases h⟩
      have hq : chart m z.1 = .rim b := dite_eq_left hz
      have hw : punctChart m p z = w := Subtype.ext hq
      have hs : misses p z.1 := ⟨none,p.2,hz⟩
      rewrite [hw,hfix z hs t,hq]
      rfl
    · let x : Inside g := ⟨z.1,hz⟩
      have hn : (Space.face x : Space g m) ≠ .face p :=
        fun h => z.2 (congrArg Subtype.val (Space.face.inj h))
      let w : Punct m p := ⟨.face x,hn⟩
      have hw : punctChart m p z = w := Subtype.ext (chart_inside m x)
      rewrite [hw]
      rfl
  have hd : Continuous d := by
    apply descend_continuous m p
    have e : d ∘ punctChart m p = (fun z => A.curry z) := by
      funext z
      apply ContinuousMap.ext
      intro t
      exact hdv z t
    rw [e]
    exact A.curry.continuous
  let K := (⟨d,hd⟩ : ContinuousMap (Punct m p) (ContinuousMap Time (Space g m))).uncurry
  have hk (z : RawPunct p) (t : Time) :
      K (punctChart m p z,t) = chart m (H (z,t)) := hdv z t
  refine ⟨?_,K,?_,?_,?_,?_⟩
  · change ¬misses p p.1
    rintro ⟨i,hi,he⟩
    exact hi he
  · intro y t
    obtain ⟨z,rfl⟩ := punct_surjective m p y
    rw [hk]
    exact fun e => havoid z t ((chart_eq_face m _ p).mp e)
  · intro y
    obtain ⟨z,rfl⟩ := punct_surjective m p y
    exact (hk z timeZero).trans (congrArg (chart m) (h0 z))
  · intro y
    obtain ⟨z,rfl⟩ := punct_surjective m p y
    rw [hk]
    exact (costar_chart m p _).mpr (h1 z)
  · intro y
    obtain ⟨z,rfl⟩ := punct_surjective m p y
    intro hy t
    exact (hk z t).trans (congrArg (chart m)
      (hfix z ((costar_chart m p z.1).mp hy) t))

/- Integral cellular chains of the fan. The boundary of triangle i is its
   oriented outer edge plus spoke i minus spoke (nextSide i). The outer
   edge has coefficient zero when it is collapsed by the attaching map. -/

def incidence (m : Model) (i : Side g) (e : Edge g m) (n : ℤ) : ℤ := by
  classical
  exact match letter i m with
    | none => 0
    | some (a,r) => if a = e then (if r = true then -n else n) else 0

private theorem incidence_add (m : Model) (i : Side g) (e : Edge g m) (a b : ℤ) :
    incidence m i e (a+b) = incidence m i e a + incidence m i e b := by
  classical
  unfold incidence
  cases h : letter i m with
  | none => simp
  | some u =>
    rcases u with ⟨v,r⟩
    by_cases he : v = e
    · by_cases hr : r = true
      · simp only [ite_eq_left he,ite_eq_left hr]
        omega
      · simp [he,hr]
    · simp [he]

private theorem incidence_zero (m : Model) (i : Side g) (e : Edge g m) :
    incidence m i e 0 = 0 := by
  have h := incidence_add m i e 0 0
  rw [add_zero] at h
  omega

/-- Outer-edge coordinates of the cellular boundary. The sum groups
    opposite occurrences of each letter of a commutator. -/
def rimBoundary (m : Model) (c : Side g → ℤ) (e : Edge g m) : ℤ :=
  ∑ b : Block g,
    ((incidence m (b,0) e (c (b,0)) + incidence m (b,2) e (c (b,2))) +
     (incidence m (b,1) e (c (b,1)) + incidence m (b,3) e (c (b,3))))

private theorem rim_add (m : Model) (c d : Side g → ℤ) (e : Edge g m) :
    rimBoundary m (c+d) e = rimBoundary m c e + rimBoundary m d e := by
  unfold rimBoundary
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro b _
  simp only [Pi.add_apply,incidence_add]
  omega

private theorem rim_zero (m : Model) (e : Edge g m) :
    rimBoundary m (0 : Side g → ℤ) e = 0 := by
  unfold rimBoundary
  apply Finset.sum_eq_zero
  intro b _
  simp only [Pi.zero_apply,incidence_zero,add_zero]

private theorem opposite_cancel (i j : Side g) (e : Edge g .polygon)
    (h : (letter i .polygon = none ∧ letter j .polygon = none) ∨
      ∃ f, letter i .polygon = some (f,false) ∧ letter j .polygon = some (f,true)) :
    incidence .polygon i e 1 + incidence .polygon j e 1 = 0 := by
  classical
  unfold incidence
  rcases h with ⟨hi,hj⟩ | ⟨f,hi,hj⟩
  · simp [hi,hj]
  · by_cases he : f = e <;> simp [hi,hj,he]

/-- The signed attaching word has zero coefficient at every bouquet edge. -/
theorem attaching_boundary_zero (e : Edge g .polygon) :
    rimBoundary .polygon (fun _ : Side g => (1 : ℤ)) e = 0 := by
  unfold rimBoundary
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : b.val < g
  · obtain ⟨h0,h1,h2,h3⟩ := block_letters b h
    have ha := opposite_cancel (b,0) (b,2) e (Or.inr ⟨_,h0,h2⟩)
    have hb := opposite_cancel (b,1) (b,3) e (Or.inr ⟨_,h1,h3⟩)
    rw [ha,hb,add_zero]
  · have hh (j : Fin 4) : letter (b,j) .polygon = none := by simp [letter,h]
    have ha := opposite_cancel (b,0) (b,2) e (Or.inl ⟨hh 0,hh 2⟩)
    have hb := opposite_cancel (b,1) (b,3) e (Or.inl ⟨hh 1,hh 3⟩)
    rw [ha,hb,add_zero]

/-- The three cellular pairs in the proof. In the punctured case the
    deleted subcomplex is the deformation retract constructed above. -/
inductive Cut (g : ℕ) where
  | absolute
  | graph
  | punctured (p : Inside g)

def deleted (m : Model) : Cut g → Set (Space g m)
  | .absolute => ∅
  | .graph => skeleton g m
  | .punctured p => costar m p

/-- A cell survives in the relative complex precisely when its geometric
    realization has a point outside the deleted subcomplex. -/
def liveCell (m : Model) (A : Cut g) (F : (Node g → ℝ) → Prop) : Prop :=
  ∃ x : Disk g, F x.1 ∧ chart m x ∉ deleted m A

theorem q_deleted (A : Cut g) (y : Space g .disk) :
    q g y ∈ deleted .polygon A ↔ y ∈ deleted .disk A := by
  obtain ⟨x,rfl⟩ := chart_surjective g .disk y
  rw [q_chart]
  cases A with
  | absolute => simp [deleted]
  | graph => exact (chart_rim .polygon x).trans (chart_rim .disk x).symm
  | punctured p => exact (costar_chart .polygon p x).trans (costar_chart .disk p x).symm

private theorem q_live (A : Cut g) (F : (Node g → ℝ) → Prop) :
    liveCell .disk A F ↔ liveCell .polygon A F := by
  have h (x : Disk g) : chart .polygon x ∈ deleted .polygon A ↔
      chart .disk x ∈ deleted .disk A := by
    simpa only [q_chart] using q_deleted A (chart .disk x)
  constructor
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,hx,fun he => hn ((h x).mp he)⟩
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,hx,fun he => hn ((h x).mpr he)⟩

def kept (A : Cut g) (F : (Node g → ℝ) → Prop) : Prop :=
  match A with
  | .punctured p => F p.1.1
  | _ => True

def keepTriangle (A : Cut g) (i : Side g) : Prop := kept A (triangle i)

def keepSpoke (A : Cut g) (i : Side g) : Prop := kept A (spoke i)

private theorem live_iff_kept (m : Model) (A : Cut g) (F : (Node g → ℝ) → Prop)
    (hcentre : F (centre g).1)
    (hmiss : ∀ (p : Inside g) (x : Disk g), F x.1 → ¬F p.1.1 → chart m x ∈ costar m p) :
    liveCell m A F ↔ kept A F := by
  cases A with
  | absolute =>
    refine ⟨fun _ => trivial,fun _ => ⟨centre g,hcentre,?_⟩⟩
    simp [deleted]
  | graph =>
    refine ⟨fun _ => trivial,fun _ => ⟨centre g,hcentre,?_⟩⟩
    have hn : (centre g).1 none ≠ 0 := by simp [centre,basisPoint]
    exact fun h => hn ((chart_rim m (centre g)).mp h)
  | punctured p =>
    constructor
    · rintro ⟨x,hx,hn⟩
      change F p.1.1
      by_contra h
      exact hn (hmiss p x hx h)
    · intro hp
      refine ⟨p.1,hp,?_⟩
      rw [chart_inside m p]
      exact (puncture_model m p).1

private theorem triangle_live (m : Model) (A : Cut g) (i : Side g) :
    liveCell m A (triangle i) ↔ keepTriangle A i :=
  live_iff_kept m A (triangle i) (fun j hj _ => centre_spoke i j hj)
    (fun p x hx hp => (costar_cells m p x).mpr (Or.inr (Or.inl ⟨i,hx,hp⟩)))

private theorem spoke_live (m : Model) (A : Cut g) (i : Side g) :
    liveCell m A (spoke i) ↔ keepSpoke A i :=
  live_iff_kept m A (spoke i) (centre_spoke i)
    (fun p x hx hp => (costar_cells m p x).mpr (Or.inr (Or.inr ⟨i,hx,hp⟩)))

/-- Relative oriented one-cells. The whole rim is removed in each
    nonabsolute pair. -/
inductive OneCell (g : ℕ) (m : Model) (A : Cut g) where
  | radial (i : Side g) (hi : liveCell m A (spoke i))
  | outer (e : Edge g m) (ha : A = .absolute)

def boundaryCoeff (m : Model) (A : Cut g) (c : Side g → ℤ) : OneCell g m A → ℤ
  | .radial i _ => c i - c (prevSide i)
  | .outer e _ => rimBoundary m c e

/-- The integral cellular differential, using extension by zero for
    deleted triangles and projecting away the deleted edges. -/
def cellularBoundary (g : ℕ) (m : Model) (A : Cut g) :
    (Side g → ℤ) →+ (OneCell g m A → ℤ) where
  toFun := boundaryCoeff m A
  map_zero' := by
    funext e
    cases e with
    | radial i _ => exact sub_self (0 : ℤ)
    | outer e _ => exact rim_zero m e
  map_add' c d := by
    funext e
    cases e with
    | radial i _ =>
      change c i + d i - (c (prevSide i) + d (prevSide i)) =
        (c i - c (prevSide i)) + (d i - d (prevSide i))
      omega
    | outer e _ => exact rim_add m c d e

/-- The kernel of the cellular differential on relative two-chains.
    Extension by zero embeds those chains into the finite free group
    on all oriented fan triangles. There are no degree-three boundaries. -/
def topCycles (g : ℕ) (m : Model) (A : Cut g) : AddSubgroup (Side g → ℤ) where
  carrier := {c | (∀ i, ¬liveCell m A (triangle i) → c i = 0) ∧
    cellularBoundary g m A c = 0}
  zero_mem' := ⟨fun _ _ => rfl,map_zero (cellularBoundary g m A)⟩
  add_mem' := by
    intro c d hc hd
    refine ⟨?_,?_⟩
    · intro i hi
      change c i + d i = 0
      rw [hc.1 i hi,hd.1 i hi,add_zero]
    · rw [map_add,hc.2,hd.2,add_zero]
  neg_mem' := by
    intro c hc
    refine ⟨?_,?_⟩
    · intro i hi
      change -c i = 0
      rw [hc.1 i hi,neg_zero]
    · rw [map_neg,hc.2,neg_zero]

abbrev H2 (g : ℕ) (m : Model) (A : Cut g) := ↥(topCycles g m A)

abbrev CycleEquations (m : Model) (A : Cut g) (c : Side g → ℤ) : Prop :=
  (∀ i, ¬keepTriangle A i → c i = 0) ∧
  (∀ i, keepSpoke A i → c i = c (prevSide i)) ∧
  (A = .absolute → ∀ e, rimBoundary m c e = 0)

private theorem cycle_iff (m : Model) (A : Cut g) (c : Side g → ℤ) :
    c ∈ topCycles g m A ↔ CycleEquations m A c := by
  constructor
  · intro hc
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact hc.1 i (fun h => hi ((triangle_live m A i).mp h))
    · intro i hi
      have h : c i - c (prevSide i) = 0 :=
        congrFun hc.2 (.radial i ((spoke_live m A i).mpr hi))
      exact sub_eq_zero.mp h
    · intro ha e
      exact congrFun hc.2 (.outer e ha)
  · rintro ⟨h0,hs,he⟩
    refine ⟨?_,?_⟩
    · intro i hi
      exact h0 i (fun h => hi ((triangle_live m A i).mpr h))
    · funext e
      cases e with
      | radial i hi =>
        change c i - c (prevSide i) = 0
        exact sub_eq_zero.mpr (hs i ((spoke_live m A i).mp hi))
      | outer e ha => exact he ha e

private theorem cycle_equations {m : Model} {A : Cut g} (z : H2 g m A) :
    CycleEquations m A z.1 := (cycle_iff m A z.1).mp z.2

/-- The map H₂(X) → H₂(X,W). No two-cell is lost in this pair. -/
def relative (g : ℕ) (m : Model) : H2 g m .absolute →+ H2 g m .graph where
  toFun z := ⟨z.1,(cycle_iff m .graph z.1).mpr
    ⟨(cycle_equations z).1,(cycle_equations z).2.1,by intro h; cases h⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The graph has zero degree-two cellular chain group. The resulting
    injectivity in the pair sequence holds directly on coefficients. -/
theorem relative_injective (g : ℕ) (m : Model) : Function.Injective (relative g m) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : H2 g m .graph => z.1) h

/-- The connecting homomorphism takes the outer boundary of a relative
    cycle. The bouquet has one vertex, so every integral edge chain is
    a cycle, and its cellular complex has no two-cells. -/
def connecting (g : ℕ) : H2 g .polygon .graph →+ (Edge g .polygon → ℤ) where
  toFun z := rimBoundary .polygon z.1
  map_zero' := funext (rim_zero (g := g) .polygon)
  map_add' z w := funext (rim_add .polygon z.1 w.1)

theorem pair_exact (b : H2 g .polygon .graph) :
    (∃ z : H2 g .polygon .absolute, relative g .polygon z = b) ↔ connecting g b = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact funext ((cycle_equations z).2.2 rfl)
  · intro h
    have hc : ∀ e, rimBoundary .polygon b.1 e = 0 := fun e => congrFun h e
    exact ⟨⟨b.1,(cycle_iff .polygon .absolute b.1).mpr
      ⟨(cycle_equations b).1,(cycle_equations b).2.1,fun _ => hc⟩⟩,rfl⟩

/-- When the rim has been removed, identifying the surviving geometric
    cells preserves the relative differential on every spoke. -/
def changeRim (g : ℕ) (m n : Model) (A : Cut g) (ha : A ≠ .absolute)
    (same : ∀ F : (Node g → ℝ) → Prop, liveCell m A F ↔ liveCell n A F) :
    H2 g m A →+ H2 g n A where
  toFun z := ⟨z.1,by
    refine ⟨?_,?_⟩
    · intro i hi
      exact z.2.1 i (fun h => hi ((same (triangle i)).mp h))
    · funext e
      cases e with
      | radial i hi =>
        change z.1 i - z.1 (prevSide i) = 0
        exact congrFun z.2.2 (.radial i ((same (spoke i)).mpr hi))
      | outer _ h => exact (ha h).elim⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The characteristic map preserves the parametrizations of every
    two-cell, by q_chart. Its relative chain map therefore has degree
    positive one on each surviving oriented triangle. -/
def qRelative (g : ℕ) : H2 g .disk .graph →+ H2 g .polygon .graph :=
  changeRim g .disk .polygon .graph (by intro h; cases h) (q_live (g := g) .graph)

def qLocal (p : Inside g) :
    H2 g .disk (.punctured p) →+ H2 g .polygon (.punctured p) :=
  changeRim g .disk .polygon (.punctured p) (by intro h; cases h)
    (q_live (.punctured p))

/-- Cellular excision on the open face. The punctured complements retract
    to the deleted subcomplexes, and q identifies the surviving bases.
    The inverse on homology uses the same identification in reverse. -/
theorem local_excision (p : Inside g) :
    PunctureModel .disk p ∧ PunctureModel .polygon p ∧ Function.Bijective (qLocal p) := by
  refine ⟨puncture_model .disk p,puncture_model .polygon p,?_,?_⟩
  · intro x y h
    apply Subtype.ext
    exact congrArg (fun z : H2 g .polygon (.punctured p) => z.1) h
  · intro y
    exact ⟨changeRim g .polygon .disk (.punctured p) (by intro h; cases h)
      (fun F => (q_live (.punctured p) F).symm) y,rfl⟩

/-- The positive relative fundamental cycle of the oriented disk. -/
def diskClass (g : ℕ) : H2 g .disk .graph :=
  ⟨fun _ => 1,(cycle_iff (g := g) .disk .graph (fun _ => 1)).mpr
    ⟨fun _ h => (h trivial).elim,fun _ _ => rfl,by intro h; cases h⟩⟩

def restrictChain (p : Inside g) (c : Side g → ℤ) (i : Side g) : ℤ := by
  classical
  exact if triangle i p.1.1 then c i else 0

/-- The relative map to the local pair is restriction to the triangles
    whose closures contain p, as calculated in triangle_live. -/
def restrictAt (m : Model) (p : Inside g) :
    H2 g m .graph →+ H2 g m (.punctured p) where
  toFun z := ⟨restrictChain p z.1,by
    apply (cycle_iff m (.punctured p) (restrictChain p z.1)).mpr
    refine ⟨?_,?_,?_⟩
    · intro i hi
      change ¬triangle i p.1.1 at hi
      simp [restrictChain,hi]
    · intro i hi
      change spoke i p.1.1 at hi
      have hl : triangle i p.1.1 := fun j hj _ => hi j hj
      have hr : triangle (prevSide i) p.1.1 := by
        intro j _ hj
        rw [next_prev] at hj
        exact hi j hj
      unfold restrictChain
      rw [ite_eq_left hl,ite_eq_left hr]
      exact (cycle_equations z).2.1 i trivial
    · intro h; cases h⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    change restrictChain p 0 i = 0
    simp [restrictChain]
  map_add' z w := by
    apply Subtype.ext
    funext i
    change restrictChain p (z.1 + w.1) i = restrictChain p z.1 i + restrictChain p w.1 i
    by_cases h : triangle i p.1.1 <;> simp [restrictChain,h]

def localImage (p : Inside g) :
    H2 g .polygon .absolute →+ H2 g .polygon (.punctured p) :=
  (restrictAt .polygon p).comp (relative g .polygon)

def diskOrientation (p : Inside g) : H2 g .disk (.punctured p) :=
  restrictAt .disk p (diskClass g)

theorem localization_natural (p : Inside g) (z : H2 g .disk .graph) :
    restrictAt .polygon p (qRelative g z) = qLocal p (restrictAt .disk p z) := rfl

/- The generator calculation includes points on radial edges and at the
   centre. At the centre all the radial equations are needed. -/

private theorem incident_coefficients (p : Inside g) (c : Side g → ℤ)
    (hc : ∀ i, spoke i p.1.1 → c i = c (prevSide i))
    (i j : Side g) (hi : triangle i p.1.1) (hj : triangle j p.1.1) : c i = c j := by
  by_cases h : ∃ k : Side g, p.1.1 (some k) ≠ 0
  · obtain ⟨k,hk⟩ := h
    have incident (s : Side g) (hs : triangle s p.1.1) :
        s = k ∨ s = prevSide k := by
      by_cases he : k = s
      · exact Or.inl he.symm
      right
      have hn : k = nextSide s := by
        by_contra hne
        exact hk (hs k he hne)
      rw [hn,prev_next]
    have join : triangle k p.1.1 → triangle (prevSide k) p.1.1 → c k = c (prevSide k) := by
      intro a b
      apply hc
      intro t htk
      by_cases ht : t = nextSide k
      · subst t
        exact b (nextSide k) (distinct_neighbors k) (by rw [next_prev]; exact htk)
      exact a t htk ht
    rcases incident i hi with ei | ei <;> rcases incident j hj with ej | ej
    · rw [ei,ej]
    · rw [ei] at hi ⊢
      rw [ej] at hj ⊢
      exact join hi hj
    · rw [ei] at hi ⊢
      rw [ej] at hj ⊢
      exact (join hj hi).symm
    · rw [ei,ej]
  · refine cyclic_coefficients c ?_ i j
    intro s
    apply hc
    intro t _
    by_contra hn
    exact h ⟨t,hn⟩

private theorem surviving_coefficients (A : Cut g) (c : Side g → ℤ)
    (h : ∀ i, keepSpoke A i → c i = c (prevSide i))
    (i j : Side g) (hi : keepTriangle A i) (hj : keepTriangle A j) : c i = c j := by
  cases A with
  | absolute => exact cyclic_coefficients c (fun s => h s trivial) i j
  | graph => exact cyclic_coefficients c (fun s => h s trivial) i j
  | punctured p => exact incident_coefficients p c h i j hi hj

private theorem surviving_triangle (A : Cut g) : ∃ i, keepTriangle A i := by
  cases A with
  | absolute => exact ⟨(firstBlock g,0),trivial⟩
  | graph => exact ⟨(firstBlock g,0),trivial⟩
  | punctured p => exact p.1.2.2.2

/-- A generator with its integral coordinate uniquely determined. -/
def IntegralGenerator {m : Model} {A : Cut g} (x : H2 g m A) : Prop :=
  ∀ y : H2 g m A, ∃! n : ℤ, y = n • x

private theorem smul_coefficient {m : Model} {A : Cut g}
    (x : H2 g m A) (n : ℤ) (i : Side g) :
    (n • x : H2 g m A).1 i = n * x.1 i := by
  let ev : H2 g m A →+ ℤ :=
    { toFun := fun z => z.1 i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (n • x) = n * ev x
  rw [map_zsmul]
  simp

private theorem generator_of_ones {m : Model} {A : Cut g} (x : H2 g m A)
    (hx : ∀ i, keepTriangle A i → x.1 i = 1) : IntegralGenerator x := by
  obtain ⟨i,hi⟩ := surviving_triangle A
  intro y
  refine ⟨y.1 i,?_,?_⟩
  · apply Subtype.ext
    funext j
    rw [smul_coefficient]
    by_cases hj : keepTriangle A j
    · rw [hx j hj,mul_one]
      exact surviving_coefficients A y.1 (cycle_equations y).2.1 j i hj hi
    · rw [(cycle_equations y).1 j hj,(cycle_equations x).1 j hj,mul_zero]
  · intro n hn
    have he := congrArg (fun z : H2 g m A => z.1 i) hn
    change y.1 i = (n • x : H2 g m A).1 i at he
    rw [smul_coefficient,hx i hi,mul_one] at he
    exact he.symm

theorem diskClass_generator (g : ℕ) : IntegralGenerator (diskClass g) :=
  generator_of_ones (diskClass g) (fun _ _ => rfl)

theorem positive_local_generators (p : Inside g) :
    IntegralGenerator (diskOrientation p) ∧
    IntegralGenerator (qLocal p (diskOrientation p)) := by
  have h (i : Side g) (hi : keepTriangle (.punctured p) i) :
      (diskOrientation p).1 i = 1 := by
    change triangle i p.1.1 at hi
    change restrictChain p (fun _ => 1) i = 1
    simp [restrictChain,hi]
  exact ⟨generator_of_ones (diskOrientation p) h,
    generator_of_ones (qLocal p (diskOrientation p)) h⟩

/-- The unique absolute integral class of the positive polygon face.
    Its image in H₂(X_g,W_g) is the characteristic image of the oriented
    relative disk class. Uniqueness refers to that equality alone.
    At every interior point its local image is the positive generator
    transported from the disk by the characteristic map. -/
theorem integralClass (g : ℕ) :
    ∃ u : H2 g .polygon .absolute,
      relative g .polygon u = qRelative g (diskClass g) ∧
      (∀ v : H2 g .polygon .absolute,
        relative g .polygon v = qRelative g (diskClass g) → v = u) ∧
      ∀ p : Inside g,
        localImage p u = qLocal p (diskOrientation p) ∧
        IntegralGenerator (localImage p u) ∧
        IntegralGenerator (diskOrientation p) ∧
        Function.Bijective (qLocal p) := by
  have hb : connecting g (qRelative g (diskClass g)) = 0 := by
    funext e
    exact attaching_boundary_zero e
  obtain ⟨u,hu⟩ := (pair_exact (qRelative g (diskClass g))).mpr hb
  refine ⟨u,hu,?_,?_⟩
  · intro v hv
    exact relative_injective g .polygon (hv.trans hu.symm)
  · intro p
    have hp : localImage p u = qLocal p (diskOrientation p) :=
      (congrArg (restrictAt .polygon p) hu).trans (localization_natural p (diskClass g))
    obtain ⟨hd,hq⟩ := positive_local_generators p
    refine ⟨hp,?_,hd,(local_excision p).2.2⟩
    rw [hp]
    exact hq

end

end NzLean.HolomorphicConnections.PolygonFace