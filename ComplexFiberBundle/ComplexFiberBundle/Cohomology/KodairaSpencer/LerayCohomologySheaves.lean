import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, §3.1, proof of Lemma 3.6, at the
invocation of the construction of the Leray edge morphism.

We use the underlying morphism of complex ringed spaces of the
holomorphic fibration. The proof works for every such morphism.
Sheaves are described by stalks and locally representable sections.

In degree one it suffices to embed the coefficient sheaf in an
injective sheaf and resolve its cokernel by discontinuous sections.
We use the product of skyscrapers coinduced from the complex vector
spaces of the stalks. Representatives on opens are total families,
with equality tested on the open in question.

The two constructions compared below are germs of cohomology classes
and cohomology of stalk complexes. The edge is constructed using the
projection of total degree-one cocycles to column zero of the Godement
double complex on the base.
-/

noncomputable section

namespace NzLean.HolomorphicConnections.LerayEdge

open TopologicalSpace

universe u

variable {X S A B : Type u} [TopologicalSpace X] [TopologicalSpace S]
  [AddCommGroup A] [AddCommGroup B]

private theorem quotient_zero (N : AddSubgroup A) (a : A) :
    QuotientAddGroup.mk' N a = 0 ↔ a ∈ N := by
  change (QuotientAddGroup.mk a : A ⧸ N) = 0 ↔ a ∈ N
  rw [QuotientAddGroup.eq_zero_iff]

/-- Cycles and boundaries in a common group of representatives. -/
structure Stage (A : Type u) [AddCommGroup A] where
  Z : AddSubgroup A
  B : AddSubgroup A
  inclusion : B ≤ Z

namespace Stage

variable (D : Stage A)

abbrev H := (↥D.Z) ⧸ (D.B.comap D.Z.subtype)

def cl (z : A) (hz : z ∈ D.Z) : D.H :=
  QuotientAddGroup.mk' (D.B.comap D.Z.subtype) ⟨z, hz⟩

theorem representative (a : D.H) : ∃ z : A, ∃ hz : z ∈ D.Z, D.cl z hz = a := by
  obtain ⟨z, h⟩ := QuotientAddGroup.mk'_surjective (D.B.comap D.Z.subtype) a
  exact ⟨z.1, z.2, h⟩

theorem cl_zero {z : A} {hz : z ∈ D.Z} : D.cl z hz = 0 ↔ z ∈ D.B :=
  quotient_zero (D.B.comap D.Z.subtype) ⟨z, hz⟩

theorem cl_eq {z w : A} {hz : z ∈ D.Z} {hw : w ∈ D.Z} :
    D.cl z hz = D.cl w hw ↔ z - w ∈ D.B := by
  let q := QuotientAddGroup.mk' (D.B.comap D.Z.subtype)
  change q ⟨z, hz⟩ = q ⟨w, hw⟩ ↔ z - w ∈ D.B
  rw [← sub_eq_zero, ← map_sub]
  exact quotient_zero (D.B.comap D.Z.subtype) (⟨z, hz⟩ - ⟨w, hw⟩)

def send (E : Stage B) (f : A →+ B)
    (hz : ∀ z, z ∈ D.Z → f z ∈ E.Z)
    (hb : ∀ z, z ∈ D.B → f z ∈ E.B) : D.H →+ E.H := by
  let g : (↥D.Z) →+ (↥E.Z) :=
    { toFun := fun z => ⟨f z.1, hz z.1 z.2⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f a.1 b.1) }
  exact QuotientAddGroup.map (D.B.comap D.Z.subtype)
    (E.B.comap E.Z.subtype) g (by
      intro a ha
      exact hb a.1 ha)

end Stage

/-- A subgroup condition on a germ holds when it holds on some
neighborhood. Intersections of neighborhoods give closure under addition. -/
def around (L : Opens S → AddSubgroup A)
    (r : ∀ {U V : Opens S}, U ≤ V → L V ≤ L U) (x : S) : AddSubgroup A where
  carrier := {a | ∃ U : Opens S, x ∈ U ∧ a ∈ L U}
  zero_mem' := ⟨⊤, by trivial, (L ⊤).zero_mem⟩
  add_mem' := by
    rintro a b ⟨U, hx, ha⟩ ⟨V, hy, hb⟩
    exact ⟨U ⊓ V, ⟨hx, hy⟩,
      (L (U ⊓ V)).add_mem (r inf_le_left ha) (r inf_le_right hb)⟩
  neg_mem' := by
    rintro a ⟨U, hx, ha⟩
    exact ⟨U, hx, (L U).neg_mem ha⟩

/-- Restriction keeps the representative and changes the open on
which its cycle and boundary conditions are tested. -/
structure Family (S A : Type u) [TopologicalSpace S] [AddCommGroup A] where
  obj : Opens S → Stage A
  rz : ∀ {U V : Opens S}, U ≤ V → (obj V).Z ≤ (obj U).Z
  rb : ∀ {U V : Opens S}, U ≤ V → (obj V).B ≤ (obj U).B

namespace Family

variable (P : Family S A)

abbrev H (U : Opens S) := (P.obj U).H

def res {U V : Opens S} (i : U ≤ V) : P.H V →+ P.H U :=
  (P.obj V).send (P.obj U) (AddMonoidHom.id A)
    (fun _ h => P.rz i h) (fun _ h => P.rb i h)

theorem res_cl {U V : Opens S} (i : U ≤ V) (z : A) (hz : z ∈ (P.obj V).Z) :
    P.res i ((P.obj V).cl z hz) = (P.obj U).cl z (P.rz i hz) := rfl

theorem res_id (U : Opens S) (a : P.H U) : P.res (le_refl U) a = a := by
  obtain ⟨z, hz, rfl⟩ := (P.obj U).representative a
  rfl

theorem res_comp {U V W : Opens S} (i : U ≤ V) (j : V ≤ W) (a : P.H W) :
    P.res i (P.res j a) = P.res (i.trans j) a := by
  obtain ⟨z, hz, rfl⟩ := (P.obj W).representative a
  rfl

/-- Degree-one cohomology of the stalk complex. -/
def fiber (x : S) : Stage A where
  Z := around (fun U => (P.obj U).Z) P.rz x
  B := around (fun U => (P.obj U).B) P.rb x
  inclusion := by
    rintro a ⟨U, hx, ha⟩
    exact ⟨U, hx, (P.obj U).inclusion ha⟩

def toFiber {U : Opens S} {x : S} (hx : x ∈ U) : P.H U →+ (P.fiber x).H :=
  (P.obj U).send (P.fiber x) (AddMonoidHom.id A)
    (fun _ h => ⟨U, hx, h⟩) (fun _ h => ⟨U, hx, h⟩)

theorem toFiber_cl {U : Opens S} {x : S} (hx : x ∈ U)
    (z : A) (hz : z ∈ (P.obj U).Z) :
    P.toFiber hx ((P.obj U).cl z hz) = (P.fiber x).cl z ⟨U, hx, hz⟩ := rfl

theorem toFiber_res {U V : Opens S} (i : U ≤ V) {x : S} (hx : x ∈ U)
    (a : P.H V) : P.toFiber hx (P.res i a) = P.toFiber (i hx) a := by
  obtain ⟨z, hz, rfl⟩ := (P.obj V).representative a
  rfl

/-- Exactness of passage to germs in degree one. Equality modulo a
boundary in the stalk is equality on a common smaller neighborhood. -/
theorem fiber_eq_iff {U V : Opens S} {x : S} (hu : x ∈ U) (hv : x ∈ V)
    (a : P.H U) (b : P.H V) :
    P.toFiber hu a = P.toFiber hv b ↔
      ∃ W : Opens S, x ∈ W ∧ ∃ i : W ≤ U, ∃ j : W ≤ V,
        P.res i a = P.res j b := by
  obtain ⟨z, hz, rfl⟩ := (P.obj U).representative a
  obtain ⟨w, hw, rfl⟩ := (P.obj V).representative b
  have hz' : z ∈ (P.fiber x).Z := ⟨U, hu, hz⟩
  have hw' : w ∈ (P.fiber x).Z := ⟨V, hv, hw⟩
  have he : P.toFiber hu ((P.obj U).cl z hz) =
      P.toFiber hv ((P.obj V).cl w hw) ↔ z - w ∈ (P.fiber x).B :=
    (P.fiber x).cl_eq (z := z) (w := w) (hz := hz') (hw := hw')
  have eqW (W : Opens S) (i : W ≤ U) (j : W ≤ V) :
      P.res i ((P.obj U).cl z hz) = P.res j ((P.obj V).cl w hw) ↔
        z - w ∈ (P.obj W).B :=
    (P.obj W).cl_eq (z := z) (w := w) (hz := P.rz i hz) (hw := P.rz j hw)
  refine he.trans ?_
  constructor
  · rintro ⟨W, hx, h⟩
    have i : W ⊓ (U ⊓ V) ≤ U := le_trans inf_le_right inf_le_left
    have j : W ⊓ (U ⊓ V) ≤ V := le_trans inf_le_right inf_le_right
    exact ⟨W ⊓ (U ⊓ V), ⟨hx, hu, hv⟩, i, j,
      (eqW _ i j).mpr (P.rb (show W ⊓ (U ⊓ V) ≤ W from inf_le_left) h)⟩
  · rintro ⟨W, hx, i, j, h⟩
    exact ⟨W, hx, (eqW W i j).mp h⟩

/-- Pointed-open representatives for germs of the cohomology presheaf. -/
structure Patch (Q : Family S A) (x : S) where
  U : Opens S
  mem : x ∈ U
  val : Q.H U

def germRel (x : S) : Setoid (P.Patch x) where
  r p q := ∃ W : Opens S, x ∈ W ∧ ∃ i : W ≤ p.U, ∃ j : W ≤ q.U,
    P.res i p.val = P.res j q.val
  iseqv := by
    constructor
    · intro p
      exact (P.fiber_eq_iff p.mem p.mem p.val p.val).mp rfl
    · intro p q h
      exact (P.fiber_eq_iff q.mem p.mem q.val p.val).mp
        ((P.fiber_eq_iff p.mem q.mem p.val q.val).mpr h).symm
    · intro p q r h k
      exact (P.fiber_eq_iff p.mem r.mem p.val r.val).mp
        (((P.fiber_eq_iff p.mem q.mem p.val q.val).mpr h).trans
          ((P.fiber_eq_iff q.mem r.mem q.val r.val).mpr k))

def Germ (x : S) := Quotient (P.germRel x)

def germToFiber (x : S) : P.Germ x → (P.fiber x).H :=
  Quotient.lift (fun p : P.Patch x => P.toFiber p.mem p.val) (by
    intro p q h
    exact (P.fiber_eq_iff p.mem q.mem p.val q.val).mpr h)

/-- Every stalk cycle has a representative on a neighborhood. -/
def germEquiv (x : S) : P.Germ x ≃ (P.fiber x).H :=
  Equiv.ofBijective (P.germToFiber x) (by
    constructor
    · intro a b h
      obtain ⟨p, rfl⟩ := Quotient.exists_rep a
      obtain ⟨q, rfl⟩ := Quotient.exists_rep b
      apply Quotient.sound
      exact (P.fiber_eq_iff p.mem q.mem p.val q.val).mp h
    · intro a
      obtain ⟨z, hz, rfl⟩ := (P.fiber x).representative a
      obtain ⟨U, hx, h⟩ := hz
      exact ⟨Quotient.mk (P.germRel x) ⟨U, hx, (P.obj U).cl z h⟩, rfl⟩)

instance germGroup (x : S) : AddCommGroup (P.Germ x) :=
  (P.germEquiv x).addCommGroup

def compare (x : S) : P.Germ x ≃+ (P.fiber x).H where
  toEquiv := P.germEquiv x
  map_add' := by
    intro a b
    change P.germEquiv x ((P.germEquiv x).symm
      (P.germEquiv x a + P.germEquiv x b)) = _
    exact (P.germEquiv x).apply_symm_apply _

/-- The transported group law agrees with addition of representatives. -/
def germ {U : Opens S} {x : S} (hx : x ∈ U) : P.H U →+ P.Germ x where
  toFun a := Quotient.mk (P.germRel x) ⟨U, hx, a⟩
  map_zero' := by
    apply (P.compare x).injective
    exact (map_zero (P.toFiber hx)).trans (map_zero (P.compare x)).symm
  map_add' := by
    intro a b
    let q : P.H U → P.Germ x := fun c => Quotient.mk (P.germRel x) ⟨U, hx, c⟩
    apply (P.compare x).injective
    exact (map_add (P.toFiber hx) a b).trans
      (map_add (P.compare x) (q a) (q b)).symm

theorem compare_germ {U : Opens S} {x : S} (hx : x ∈ U) (a : P.H U) :
    P.compare x (P.germ hx a) = P.toFiber hx a := rfl

end Family

/-- Local sections generated by the indicated open-set representatives.
The sheaf gluing property is proved below. -/
structure Atlas (P : Family S A) where
  F : S → Type u
  [grp : ∀ x, AddCommGroup (F x)]
  proj : ∀ {U : Opens S} {x : S}, x ∈ U → P.H U →+ F x
  proj_res : ∀ {U V : Opens S} (i : U ≤ V) {x : S} (h : x ∈ U) (a : P.H V),
    proj h (P.res i a) = proj (i h) a

namespace Atlas

variable {P : Family S A} (D : Atlas P)

instance fiberGroup (x : S) : AddCommGroup (D.F x) := D.grp x

def sect (V : Opens S) : AddSubgroup ((x : V) → D.F x.1) where
  carrier := {s | ∀ x : V, ∃ U : Opens S, x.1 ∈ U ∧ ∃ a : P.H U,
    ∀ (y : V) (hy : y.1 ∈ U), s y = D.proj hy a}
  zero_mem' := by
    intro x
    refine ⟨V, x.2, 0, ?_⟩
    intro y hy
    exact (map_zero (D.proj hy)).symm
  add_mem' := by
    intro s t hs ht x
    obtain ⟨U, hx, a, ha⟩ := hs x
    obtain ⟨W, hw, b, hb⟩ := ht x
    refine ⟨U ⊓ W, ⟨hx, hw⟩,
      P.res (inf_le_left : U ⊓ W ≤ U) a + P.res (inf_le_right : U ⊓ W ≤ W) b, ?_⟩
    intro y hy
    change s y + t y = _
    rw [ha y hy.1, hb y hy.2, map_add, D.proj_res, D.proj_res]
  neg_mem' := by
    intro s hs x
    obtain ⟨U, hx, a, ha⟩ := hs x
    refine ⟨U, hx, -a, ?_⟩
    intro y hy
    change -s y = _
    rw [ha y hy, map_neg]

def restrict {U V : Opens S} (i : U ≤ V) : D.sect V →+ D.sect U where
  toFun s := ⟨fun x => s.1 ⟨x.1, i x.2⟩, by
    intro x
    obtain ⟨W, hw, a, ha⟩ := s.2 ⟨x.1, i x.2⟩
    exact ⟨W, hw, a, fun y hy => ha ⟨y.1, i y.2⟩ hy⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def unit (V : Opens S) : P.H V →+ D.sect V where
  toFun a := ⟨fun x => D.proj x.2 a, by
    intro x
    exact ⟨V, x.2, a, fun _ _ => rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    exact map_zero (D.proj x.2)
  map_add' := by
    intro a b
    apply Subtype.ext
    funext x
    exact map_add (D.proj x.2) a b

theorem unit_res {U V : Opens S} (i : U ≤ V) (a : P.H V) :
    D.restrict i (D.unit V a) = D.unit U (P.res i a) := by
  apply Subtype.ext
  funext x
  exact (D.proj_res i x.2 a).symm

/-- Existence and uniqueness of gluing for arbitrary open covers. -/
theorem glue {ι : Type u} (V : Opens S) (U : ι → Opens S)
    (inc : ∀ j, U j ≤ V) (cover : ∀ x : V, ∃ j, x.1 ∈ U j)
    (a : ∀ j, D.sect (U j))
    (agree : ∀ j k (x : S) (hj : x ∈ U j) (hk : x ∈ U k),
      (a j).1 ⟨x, hj⟩ = (a k).1 ⟨x, hk⟩) :
    ∃! s : D.sect V, ∀ j, D.restrict (inc j) s = a j := by
  let k : V → ι := fun x => Classical.choose (cover x)
  have hk (x : V) : x.1 ∈ U (k x) := Classical.choose_spec (cover x)
  let t : (x : V) → D.F x.1 := fun x => (a (k x)).1 ⟨x.1, hk x⟩
  have ht (x : V) (j : ι) (h : x.1 ∈ U j) :
      t x = (a j).1 ⟨x.1, h⟩ := agree (k x) j x.1 (hk x) h
  have mt : t ∈ D.sect V := by
    intro x
    obtain ⟨W, hw, b, hb⟩ := (a (k x)).2 ⟨x.1, hk x⟩
    refine ⟨W ⊓ U (k x), ⟨hw, hk x⟩,
      P.res (inf_le_left : W ⊓ U (k x) ≤ W) b, ?_⟩
    intro y hy
    rw [ht y (k x) hy.2, D.proj_res]
    exact hb ⟨y.1, hy.2⟩ hy.1
  refine ⟨⟨t, mt⟩, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    funext x
    exact ht ⟨x.1, inc j x.2⟩ j x.2
  · intro s hs
    apply Subtype.ext
    funext x
    exact congrArg (fun b : D.sect (U (k x)) => b.1 ⟨x.1, hk x⟩) (hs (k x))

end Atlas

namespace Family

variable (P : Family S A)

/-- The associated sheaf of the cohomology presheaf. -/
def associated : Atlas P where
  F := P.Germ
  grp := fun x => P.germGroup x
  proj := fun {_} {_} h => P.germ h
  proj_res := by
    intro U V i x h a
    apply (P.compare x).injective
    exact P.toFiber_res i h a

/-- The cohomology sheaf of the complex. -/
def cohom : Atlas P where
  F := fun x => (P.fiber x).H
  grp := fun x => inferInstanceAs (AddCommGroup (P.fiber x).H)
  proj := fun {_} {_} h => P.toFiber h
  proj_res := by
    intro U V i x h a
    exact P.toFiber_res i h a

abbrev Sharp (V : Opens S) := ↥(P.associated.sect V)
abbrev Coh (V : Opens S) := ↥(P.cohom.sect V)

/-- Sections of the cohomology sheaf are locally represented by cycles. -/
theorem cohom_sections (V : Opens S) (s : (x : V) → (P.fiber x.1).H) :
    s ∈ P.cohom.sect V ↔
      ∀ x : V, ∃ U : Opens S, x.1 ∈ U ∧ ∃ z : A, ∃ hz : z ∈ (P.obj U).Z,
        ∀ (y : V) (hy : y.1 ∈ U), s y = (P.fiber y.1).cl z ⟨U, hy, hz⟩ := by
  constructor
  · intro h x
    obtain ⟨U, hx, a, ha⟩ := h x
    obtain ⟨z, hz, rfl⟩ := (P.obj U).representative a
    exact ⟨U, hx, z, hz, ha⟩
  · intro h x
    obtain ⟨U, hx, z, hz, ha⟩ := h x
    exact ⟨U, hx, (P.obj U).cl z hz, ha⟩

/-- The stalk comparison induces the canonical isomorphism on sections. -/
def canonical (V : Opens S) : P.Sharp V ≃+ P.Coh V where
  toFun s := ⟨fun x => P.compare x.1 (s.1 x), by
    intro x
    obtain ⟨U, hx, a, ha⟩ := s.2 x
    refine ⟨U, hx, a, ?_⟩
    intro y hy
    exact congrArg (P.compare y.1) (ha y hy)⟩
  invFun t := ⟨fun x => (P.compare x.1).symm (t.1 x), by
    intro x
    obtain ⟨U, hx, a, ha⟩ := t.2 x
    refine ⟨U, hx, a, ?_⟩
    intro y hy
    apply (P.compare y.1).injective
    exact ((P.compare y.1).apply_symm_apply (t.1 y)).trans (ha y hy)⟩
  left_inv := by
    intro s
    apply Subtype.ext
    funext x
    exact (P.compare x.1).symm_apply_apply (s.1 x)
  right_inv := by
    intro t
    apply Subtype.ext
    funext x
    exact (P.compare x.1).apply_symm_apply (t.1 x)
  map_add' := by
    intro s t
    apply Subtype.ext
    funext x
    exact map_add (P.compare x.1) (s.1 x) (t.1 x)

theorem canonical_res {U V : Opens S} (i : U ≤ V) (s : P.Sharp V) :
    P.cohom.restrict i (P.canonical V s) =
      P.canonical U (P.associated.restrict i s) := rfl

theorem canonical_unit (V : Opens S) (a : P.H V) :
    P.canonical V (P.associated.unit V a) = P.cohom.unit V a := by
  apply Subtype.ext
  funext x
  exact P.compare_germ x.2 a

/-- Local generation by classes forces uniqueness of the comparison. -/
theorem canonical_unique (e : ∀ V, P.Sharp V → P.Coh V)
    (nat : ∀ {U V : Opens S} (i : U ≤ V) (s : P.Sharp V),
      P.cohom.restrict i (e V s) = e U (P.associated.restrict i s))
    (onClasses : ∀ V a, e V (P.associated.unit V a) = P.cohom.unit V a)
    (V : Opens S) (s : P.Sharp V) : e V s = P.canonical V s := by
  apply Subtype.ext
  funext x
  obtain ⟨U, hx, a, ha⟩ := s.2 x
  let W := U ⊓ V
  have i : W ≤ V := inf_le_right
  have j : W ≤ U := inf_le_left
  have hsec : P.associated.restrict i s = P.associated.unit W (P.res j a) := by
    apply Subtype.ext
    funext y
    exact (ha ⟨y.1, i y.2⟩ (j y.2)).trans (P.associated.proj_res j y.2 a).symm
  have he : P.cohom.restrict i (e V s) = P.cohom.restrict i (P.canonical V s) := by
    rw [nat i, P.canonical_res i, hsec, onClasses, P.canonical_unit]
  exact congrArg (fun t : P.Coh W => t.1 ⟨x.1, hx, x.2⟩) he

end Family

/-- A cochain map on an open that preserves cycles and boundaries
on all smaller opens. -/
structure Transform (P : Family S A) (Q : Family S B) (V : Opens S) where
  f : A →+ B
  z : ∀ U, U ≤ V → ∀ a, a ∈ (P.obj U).Z → f a ∈ (Q.obj U).Z
  b : ∀ U, U ≤ V → ∀ a, a ∈ (P.obj U).B → f a ∈ (Q.obj U).B

namespace Transform

variable {P : Family S A} {Q : Family S B} {V : Opens S} (T : Transform P Q V)

def narrow {U : Opens S} (i : U ≤ V) : Transform P Q U where
  f := T.f
  z := fun W j => T.z W (j.trans i)
  b := fun W j => T.b W (j.trans i)

def onClass {U : Opens S} (i : U ≤ V) : P.H U →+ Q.H U :=
  (P.obj U).send (Q.obj U) T.f (T.z U i) (T.b U i)

def onFiber {x : S} (hx : x ∈ V) : (P.fiber x).H →+ (Q.fiber x).H :=
  (P.fiber x).send (Q.fiber x) T.f
    (by
      rintro a ⟨U, hu, ha⟩
      exact ⟨U ⊓ V, ⟨hu, hx⟩,
        T.z (U ⊓ V) inf_le_right a (P.rz inf_le_left ha)⟩)
    (by
      rintro a ⟨U, hu, ha⟩
      exact ⟨U ⊓ V, ⟨hu, hx⟩,
        T.b (U ⊓ V) inf_le_right a (P.rb inf_le_left ha)⟩)

theorem onFiber_spec {U : Opens S} (i : U ≤ V) {x : S} (h : x ∈ U)
    (a : P.H U) : T.onFiber (i h) (P.toFiber h a) = Q.toFiber h (T.onClass i a) := by
  obtain ⟨z, hz, rfl⟩ := (P.obj U).representative a
  rfl

def onGerm {x : S} (h : x ∈ V) : P.Germ x →+ Q.Germ x :=
  (Q.compare x).symm.toAddMonoidHom.comp
    ((T.onFiber h).comp (P.compare x).toAddMonoidHom)

/-- The induced map on pointed-open representatives of germs. -/
theorem onGerm_spec {U : Opens S} (i : U ≤ V) {x : S} (h : x ∈ U)
    (a : P.H U) : T.onGerm (i h) (P.germ h a) = Q.germ h (T.onClass i a) := by
  apply (Q.compare x).injective
  exact ((Q.compare x).apply_symm_apply (T.onFiber (i h) (P.toFiber h a))).trans
    (T.onFiber_spec i h a)

def mapSections (D : Atlas P) (E : Atlas Q)
    (g : ∀ x : V, D.F x.1 →+ E.F x.1)
    (compat : ∀ (U : Opens S) (i : U ≤ V) (y : V) (h : y.1 ∈ U) (a : P.H U),
      g y (D.proj h a) = E.proj h (T.onClass i a)) : D.sect V →+ E.sect V where
  toFun s := ⟨fun x => g x (s.1 x), by
    intro x
    obtain ⟨U, hx, a, ha⟩ := s.2 x
    let W := U ⊓ V
    have i : W ≤ V := inf_le_right
    have j : W ≤ U := inf_le_left
    refine ⟨W, ⟨hx, x.2⟩, T.onClass i (P.res j a), ?_⟩
    intro y hy
    change g y (s.1 y) = _
    rw [ha y (j hy)]
    have k := compat W i y hy (P.res j a)
    rw [D.proj_res j] at k
    exact k⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    exact map_zero (g x)
  map_add' := by
    intro s t
    apply Subtype.ext
    funext x
    exact map_add (g x) (s.1 x) (t.1 x)

def onSharp : P.Sharp V →+ Q.Sharp V :=
  T.mapSections P.associated Q.associated (fun x => T.onGerm x.2)
    (fun _ i _ h a => T.onGerm_spec i h a)

def onCoh : P.Coh V →+ Q.Coh V :=
  T.mapSections P.cohom Q.cohom (fun x => T.onFiber x.2)
    (fun _ i _ h a => T.onFiber_spec i h a)

theorem onSharp_unit (a : P.H V) :
    T.onSharp (P.associated.unit V a) = Q.associated.unit V (T.onClass le_rfl a) := by
  apply Subtype.ext
  funext x
  exact T.onGerm_spec (le_refl V) x.2 a

theorem onCoh_unit (a : P.H V) :
    T.onCoh (P.cohom.unit V a) = Q.cohom.unit V (T.onClass le_rfl a) := by
  apply Subtype.ext
  funext x
  exact T.onFiber_spec (le_refl V) x.2 a

theorem onSharp_res {U : Opens S} (i : U ≤ V) (a : P.Sharp V) :
    Q.associated.restrict i (T.onSharp a) =
      (T.narrow i).onSharp (P.associated.restrict i a) := by
  apply Subtype.ext
  funext x
  rfl

theorem onCoh_res {U : Opens S} (i : U ≤ V) (a : P.Coh V) :
    Q.cohom.restrict i (T.onCoh a) =
      (T.narrow i).onCoh (P.cohom.restrict i a) := by
  apply Subtype.ext
  funext x
  rfl

theorem natural (s : P.Sharp V) :
    Q.canonical V (T.onSharp s) = T.onCoh (P.canonical V s) := by
  apply Subtype.ext
  funext x
  exact (Q.compare x.1).apply_symm_apply (T.onFiber x.2 (P.compare x.1 (s.1 x)))

end Transform

/-!
The vertical-first calculation in column zero of the Godement double
complex. A cochain in that column is a family of stalk representatives.
A horizontal boundary test is made modulo both vertical boundaries
and germs of sections in the original row.
-/

namespace Family

variable (P : Family S A)

/-- Vertical cohomology in column zero, the product of stalk cohomologies. -/
def vertical : Stage (S → A) where
  Z :=
    { carrier := {z | ∀ x, z x ∈ (P.fiber x).Z}
      zero_mem' := by
        intro x
        exact (P.fiber x).Z.zero_mem
      add_mem' := by
        intro z w hz hw x
        exact (P.fiber x).Z.add_mem (hz x) (hw x)
      neg_mem' := by
        intro z hz x
        exact (P.fiber x).Z.neg_mem (hz x) }
  B :=
    { carrier := {z | ∀ x, z x ∈ (P.fiber x).B}
      zero_mem' := by
        intro x
        exact (P.fiber x).B.zero_mem
      add_mem' := by
        intro z w hz hw x
        exact (P.fiber x).B.add_mem (hz x) (hw x)
      neg_mem' := by
        intro z hz x
        exact (P.fiber x).B.neg_mem (hz x) }
  inclusion := by
    intro z hz x
    exact (P.fiber x).inclusion (hz x)

def component (x : S) : P.vertical.H →+ (P.fiber x).H :=
  P.vertical.send (P.fiber x)
    { toFun := fun z => z x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ h => h x) (fun _ h => h x)

theorem component_ext (a b : P.vertical.H)
    (h : ∀ x, P.component x a = P.component x b) : a = b := by
  obtain ⟨z, hz, rfl⟩ := P.vertical.representative a
  obtain ⟨w, hw, rfl⟩ := P.vertical.representative b
  refine (P.vertical.cl_eq (z := z) (w := w) (hz := hz) (hw := hw)).mpr ?_
  intro x
  exact ((P.fiber x).cl_eq (z := z x) (w := w x)
    (hz := hz x) (hw := hw x)).mp (h x)

/-- At x, the first horizontal differential is taken modulo a local
section of the original row and a family of vertical boundaries. -/
def horizontalRelations (x : S) : AddSubgroup (S → A) where
  carrier := {z | ∃ U : Opens S, x ∈ U ∧ ∃ a : A,
    ∀ y ∈ U, z y - a ∈ (P.fiber y).B}
  zero_mem' := by
    refine ⟨⊤, by trivial, 0, ?_⟩
    intro y hy
    exact (P.fiber y).B.sub_mem (P.fiber y).B.zero_mem (P.fiber y).B.zero_mem
  add_mem' := by
    rintro z w ⟨U, hu, a, ha⟩ ⟨V, hv, b, hb⟩
    refine ⟨U ⊓ V, ⟨hu, hv⟩, a + b, ?_⟩
    intro y hy
    change z y + w y - (a + b) ∈ (P.fiber y).B
    rw [show z y + w y - (a + b) = (z y - a) + (w y - b) by abel]
    exact (P.fiber y).B.add_mem (ha y hy.1) (hb y hy.2)
  neg_mem' := by
    rintro z ⟨U, hu, a, ha⟩
    refine ⟨U, hu, -a, ?_⟩
    intro y hy
    change -(z y) - (-a) ∈ (P.fiber y).B
    rw [show -(z y) - (-a) = -(z y - a) by abel]
    exact (P.fiber y).B.neg_mem (ha y hy)

def horizontalTarget (x : S) : Stage (S → A) where
  Z := ⊤
  B := P.horizontalRelations x
  inclusion := le_top

theorem horizontal_all (x : S) (z : S → A) : z ∈ (P.horizontalTarget x).Z := by
  change z ∈ (⊤ : AddSubgroup (S → A))
  trivial

/-- The differential into column one, with values in vertical cochains
modulo boundaries. This suffices to compute its kernel. -/
def horizontal (x : S) : P.vertical.H →+ (P.horizontalTarget x).H :=
  P.vertical.send (P.horizontalTarget x) (AddMonoidHom.id (S → A))
    (fun z _ => P.horizontal_all x z)
    (by
      intro z hz
      refine ⟨⊤, by trivial, 0, ?_⟩
      intro y hy
      exact (P.fiber y).B.sub_mem (hz y) (P.fiber y).B.zero_mem)

theorem horizontal_zero (x : S) (z : S → A) (hz : z ∈ P.vertical.Z) :
    P.horizontal x (P.vertical.cl z hz) = 0 ↔ z ∈ P.horizontalRelations x :=
  (P.horizontalTarget x).cl_zero (z := z) (hz := P.horizontal_all x z)

/-- E₂ in bidegree (0,1). There is no incoming horizontal differential. -/
def E2 : AddSubgroup P.vertical.H where
  carrier := {a | ∀ x, P.horizontal x a = 0}
  zero_mem' := by
    intro x
    exact map_zero (P.horizontal x)
  add_mem' := by
    intro a b ha hb x
    rw [map_add (P.horizontal x), ha x, hb x]
    exact add_zero (0 : (P.horizontalTarget x).H)
  neg_mem' := by
    intro a ha x
    exact (map_neg (P.horizontal x) a).trans
      ((congrArg Neg.neg (ha x)).trans neg_zero)

/-- Horizontal closedness of a vertical class is precisely local
representability by cycles of the original complex. -/
theorem E2_iff (a : P.vertical.H) : a ∈ P.E2 ↔
    (fun x : (⊤ : Opens S) => P.component x.1 a) ∈ P.cohom.sect ⊤ := by
  obtain ⟨z, hz, rfl⟩ := P.vertical.representative a
  constructor
  · intro h x
    obtain ⟨U, hu, c, hc⟩ := (P.horizontal_zero x.1 z hz).mp (h x.1)
    have hcyc : c ∈ (P.fiber x.1).Z := by
      have e : z x.1 - (z x.1 - c) ∈ (P.fiber x.1).Z :=
        (P.fiber x.1).Z.sub_mem (hz x.1) ((P.fiber x.1).inclusion (hc x.1 hu))
      rw [show z x.1 - (z x.1 - c) = c by abel] at e
      exact e
    obtain ⟨V, hv, hcV⟩ := hcyc
    have hcW : c ∈ (P.obj (U ⊓ V)).Z :=
      P.rz (show U ⊓ V ≤ V from inf_le_right) hcV
    refine ⟨U ⊓ V, ⟨hu, hv⟩, (P.obj (U ⊓ V)).cl c hcW, ?_⟩
    intro y hy
    have ht : c ∈ (P.fiber y.1).Z := ⟨U ⊓ V, hy, hcW⟩
    exact ((P.fiber y.1).cl_eq (z := z y.1) (w := c)
      (hz := hz y.1) (hw := ht)).mpr (hc y.1 hy.1)
  · intro h x
    obtain ⟨U, hx, b, hb⟩ := h ⟨x, by trivial⟩
    obtain ⟨w, hw, rfl⟩ := (P.obj U).representative b
    refine (P.horizontal_zero x z hz).mpr ⟨U, hx, w, ?_⟩
    intro y hy
    have hw' : w ∈ (P.fiber y).Z := ⟨U, hy, hw⟩
    exact ((P.fiber y).cl_eq (z := z y) (w := w)
      (hz := hz y) (hw := hw')).mp (hb ⟨y, by trivial⟩ hy)

def E2Sections : (↥P.E2) →+ P.Coh ⊤ where
  toFun a := ⟨fun x => P.component x.1 a.1, (P.E2_iff a.1).mp a.2⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    exact map_zero (P.component x.1)
  map_add' := by
    intro a b
    apply Subtype.ext
    funext x
    exact map_add (P.component x.1) a.1 b.1

/-- The identification E₂⁰¹ = Γ(S,ℋ¹) is an isomorphism. -/
theorem E2Sections_bijective : Function.Bijective P.E2Sections := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply P.component_ext a.1 b.1
    intro x
    exact congrArg (fun t : P.Coh ⊤ => t.1 ⟨x, by trivial⟩) h
  · intro s
    have hrep (x : S) : ∃ z : A, ∃ hz : z ∈ (P.fiber x).Z,
        (P.fiber x).cl z hz = s.1 ⟨x, by trivial⟩ :=
      (P.fiber x).representative _
    let z : S → A := fun x => Classical.choose (hrep x)
    have hz : z ∈ P.vertical.Z := by
      intro x
      obtain ⟨hx, _⟩ := Classical.choose_spec (hrep x)
      exact hx
    have he (x : (⊤ : Opens S)) :
        P.component x.1 (P.vertical.cl z hz) = s.1 x := by
      obtain ⟨hx, he⟩ := Classical.choose_spec (hrep x.1)
      exact he
    have ha : P.vertical.cl z hz ∈ P.E2 := by
      refine (P.E2_iff _).mpr ?_
      intro x
      obtain ⟨U, hu, b, hb⟩ := s.2 x
      exact ⟨U, hu, b, fun y hy => (he y).trans (hb y hy)⟩
    refine ⟨⟨P.vertical.cl z hz, ha⟩, ?_⟩
    apply Subtype.ext
    funext x
    exact he x

end Family

/-!
A sheaf of abelian groups can be given by its étalé space. The
condition `ok x` says that a family of stalk elements represents a
section near x. Locality and persistence express the local nature of
sections. Representatives and separation identify the fibers with the
stalks. Families can be extended arbitrarily outside their open.
-/

structure Etale (X : Type u) [TopologicalSpace X] (E : X → Type u)
    [∀ x, AddCommGroup (E x)] where
  ok : X → AddSubgroup ((x : X) → E x)
  locality : ∀ (x : X) (a b : (y : X) → E y), a ∈ ok x →
    ∀ U : Opens X, x ∈ U → (∀ y ∈ U, a y = b y) → b ∈ ok x
  persist : ∀ (x : X) (a : (y : X) → E y), a ∈ ok x →
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, a ∈ ok y
  representative : ∀ (x : X) (v : E x), ∃ a, a ∈ ok x ∧ a x = v
  separated : ∀ (x : X) (a : (y : X) → E y), a ∈ ok x → a x = 0 →
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, a y = 0

/-- A sheaf of commutative complex algebras in stalk coordinates. -/
structure Rings (X : Type u) [TopologicalSpace X] where
  R : X → Type u
  [ring : ∀ x, CommRing (R x)]
  [alg : ∀ x, Algebra ℂ (R x)]
  charts : Etale X R
  scalars : ∀ (x : X) (c : ℂ), (fun y => algebraMap ℂ (R y) c) ∈ charts.ok x
  product : ∀ (x : X) (a b : (y : X) → R y), a ∈ charts.ok x → b ∈ charts.ok x →
    (fun y => a y * b y) ∈ charts.ok x

instance ringsCommRing (O : Rings X) (x : X) : CommRing (O.R x) := O.ring x
instance ringsAlgebra (O : Rings X) (x : X) : Algebra ℂ (O.R x) := O.alg x

/-- Sections use extension by zero as underlying families outside V. -/
abbrev Rings.Sections (D : Rings S) (V : Opens S) :=
  {r : (x : S) → D.R x // (∀ x ∈ V, r ∈ D.charts.ok x) ∧ ∀ x ∉ V, r x = 0}

/-- An O-module sheaf, with its complex vector spaces obtained by
restriction of scalars along the structure algebra maps. -/
structure Coeff (O : Rings X) where
  E : X → Type u
  [ab : ∀ x, AddCommGroup (E x)]
  [vec : ∀ x, Module ℂ (E x)]
  [moduleR : ∀ x, Module (O.R x) (E x)]
  [tower : ∀ x, IsScalarTower ℂ (O.R x) (E x)]
  charts : Etale X E
  times : ∀ (x : X) (r : (y : X) → O.R y) (m : (y : X) → E y),
    r ∈ O.charts.ok x → m ∈ charts.ok x → (fun y => r y • m y) ∈ charts.ok x

variable {O : Rings X} {D : Rings S}

instance coeffAddGroup (G : Coeff O) (x : X) : AddCommGroup (G.E x) := G.ab x
instance coeffVector (G : Coeff O) (x : X) : Module ℂ (G.E x) := G.vec x
instance coeffModule (G : Coeff O) (x : X) : Module (O.R x) (G.E x) := G.moduleR x
instance coeffTower (G : Coeff O) (x : X) : IsScalarTower ℂ (O.R x) (G.E x) :=
  G.tower x

/-- A morphism of module sheaves in the étalé description. -/
structure SheafMap (G H : Coeff O) where
  app : ∀ x, G.E x →ₗ[ℂ] H.E x
  lin : ∀ (x : X) (r : O.R x) (v : G.E x), app x (r • v) = r • app x v
  reg : ∀ (x : X) (m : (y : X) → G.E y), m ∈ G.charts.ok x →
    (fun y => app y (m y)) ∈ H.charts.ok x

/-- For the holomorphic structure sheaves, pull is the pullback of
function germs along the given holomorphic map. -/
structure RingedMap (O : Rings X) (D : Rings S) where
  base : X → S
  continuous : Continuous base
  pull : ∀ x, D.R (base x) →+* O.R x
  reg : ∀ (x : X) (r : (y : S) → D.R y), r ∈ D.charts.ok (base x) →
    (fun y => pull y (r (base y))) ∈ O.charts.ok x

/-- A complex-linear injection splits by choosing a complement. -/
private theorem splitLinear {E F : Type u} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (i : E →ₗ[ℂ] F) (hi : Function.Injective i) :
    ∃ p : F →ₗ[ℂ] E, ∀ x, p (i x) = x := by
  have hc : ∃ N : Submodule ℂ F, IsCompl (LinearMap.range i) N :=
    Submodule.exists_isCompl _
  obtain ⟨N, hN⟩ := hc
  have decompose (v : F) : ∃ x : E, v - i x ∈ N := by
    have h : v ∈ LinearMap.range i ⊔ N := by
      rw [hN.sup_eq_top]
      trivial
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp h
    obtain ⟨x, hx⟩ := ha
    refine ⟨x, ?_⟩
    rw [hx, ← he, add_sub_cancel_left]
    exact hb
  have unique (v : F) (x y : E) (hx : v - i x ∈ N) (hy : v - i y ∈ N) : x = y := by
    apply hi
    apply sub_eq_zero.mp
    have hn : i x - i y ∈ N := by
      rw [show i x - i y = (v - i y) - (v - i x) by abel]
      exact N.sub_mem hy hx
    have hr : i x - i y ∈ LinearMap.range i := ⟨x - y, map_sub i x y⟩
    have h : i x - i y ∈ LinearMap.range i ⊓ N := ⟨hr, hn⟩
    rw [hN.inf_eq_bot] at h
    exact h
  let p : F → E := fun v => Classical.choose (decompose v)
  have hp (v : F) : v - i (p v) ∈ N := Classical.choose_spec (decompose v)
  let q : F →ₗ[ℂ] E :=
    { toFun := p
      map_add' := by
        intro a b
        refine unique (a + b) _ _ (hp (a + b)) ?_
        rw [map_add, show a + b - (i (p a) + i (p b)) =
          (a - i (p a)) + (b - i (p b)) by abel]
        exact N.add_mem (hp a) (hp b)
      map_smul' := by
        intro c a
        change p (c • a) = c • p a
        refine unique (c • a) _ _ (hp (c • a)) ?_
        rw [map_smul, ← smul_sub]
        exact N.smul_mem c (hp a) }
  refine ⟨q, ?_⟩
  intro x
  refine unique (i x) (p (i x)) x (hp (i x)) ?_
  rw [sub_self]
  exact N.zero_mem

/-- Sections of a product of skyscrapers on an open have total
representatives. In particular these sheaves are flabby. -/
theorem extendFamily {E : X → Type u} [∀ x, Zero (E x)] (U : Opens X)
    (a : (x : U) → E x.1) : ∃ b : (x : X) → E x, ∀ x : U, b x.1 = a x := by
  classical
  refine ⟨fun x => if h : x ∈ U then a ⟨x, h⟩ else 0, ?_⟩
  intro x
  exact dite_eq_left x.2

namespace Coeff

variable (G : Coeff O)

/-- The coinduced module at x. The local ring acts by precomposition
with multiplication. -/
abbrev I0 (x : X) := O.R x →ₗ[ℂ] G.E x

abbrev C0 := (x : X) → G.I0 x

def jet (x : X) (v : G.E x) : G.I0 x where
  toFun r := r • v
  map_add' r t := add_smul r t v
  map_smul' c r := smul_assoc c r v

def inc : ((x : X) → G.E x) →+ G.C0 where
  toFun m x := G.jet x (m x)
  map_zero' := by
    funext x
    apply LinearMap.ext
    intro r
    exact smul_zero r
  map_add' := by
    intro m n
    funext x
    apply LinearMap.ext
    intro r
    exact smul_add r (m x) (n x)

theorem inc_one (m : (x : X) → G.E x) (x : X) : G.inc m x 1 = m x :=
  one_smul (O.R x) (m x)

theorem inc_injective : Function.Injective G.inc := by
  intro a b h
  funext x
  have k := congrArg (fun t : G.C0 => t x 1) h
  exact (G.inc_one a x).symm.trans (k.trans (G.inc_one b x))

/-- An arrow into a product of skyscrapers is a family of maps from
the source stalks to the corresponding skyscraper modules. The rule
expresses linearity for the coinduced ring action. -/
structure Into (F H : Coeff O) where
  ev : ∀ x, F.E x →ₗ[ℂ] H.I0 x
  rule : ∀ (x : X) (v : F.E x) (r t : O.R x), ev x (r • v) t = ev x v (t * r)

def coinduce {F : Coeff O} (a : ∀ x, F.E x →ₗ[ℂ] G.E x) : Into F G where
  ev x :=
    { toFun := fun v => (a x).comp (F.jet x v)
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro r
        change a x (r • (v + w)) = a x (r • v) + a x (r • w)
        rw [smul_add, map_add]
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro r
        change a x (r • (c • v)) = c • a x (r • v)
        have e : r • (c • v) = c • (r • v) := by
          calc
            r • (c • v) = r • ((c • (1 : O.R x)) • v) := by
              rw [smul_assoc c (1 : O.R x) v, one_smul]
            _ = (r * (c • (1 : O.R x))) • v := (mul_smul _ _ _).symm
            _ = c • (r • v) := by
              rw [mul_comm, mul_smul, smul_assoc c (1 : O.R x) (r • v), one_smul]
        rw [e, map_smul] }
  rule := by
    intro x v r t
    change a x (t • (r • v)) = a x ((t * r) • v)
    rw [mul_smul]

/-- Injectivity of the first resolution term. Extend the linear maps
obtained by evaluation at 1, then coinduce. The argument is pointwise
and applies on every open subspace. -/
theorem injective_embedding_term {F H : Coeff O} (i : SheafMap F H)
    (hi : ∀ x, Function.Injective (i.app x)) (k : Into F G) :
    ∃ l : Into H G, ∀ x v, l.ev x (i.app x v) = k.ev x v := by
  let p := fun x => Classical.choose (splitLinear (i.app x) (hi x))
  have hp (x : X) (v : F.E x) : p x (i.app x v) = v :=
    Classical.choose_spec (splitLinear (i.app x) (hi x)) v
  let a : ∀ x, H.E x →ₗ[ℂ] G.E x := fun x =>
    { toFun := fun v => k.ev x (p x v) 1
      map_add' := by
        intro v w
        rw [map_add, map_add]
        rfl
      map_smul' := by
        intro c v
        rw [map_smul, map_smul]
        rfl }
  refine ⟨G.coinduce a, ?_⟩
  intro x v
  apply LinearMap.ext
  intro r
  change k.ev x (p x (r • i.app x v)) 1 = k.ev x v r
  rw [← i.lin, hp, k.rule, one_mul]

/-- The subgroup of degree-zero cochains whose germ belongs to the
embedded coefficient sheaf. -/
def vanish (x : X) : AddSubgroup G.C0 where
  carrier := {a | ∃ m : (y : X) → G.E y, m ∈ G.charts.ok x ∧
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, a y = G.inc m y}
  zero_mem' := by
    refine ⟨0, (G.charts.ok x).zero_mem, ⊤, by trivial, ?_⟩
    intro y hy
    rw [map_zero]
  add_mem' := by
    rintro a b ⟨m, hm, U, hu, ha⟩ ⟨n, hn, V, hv, hb⟩
    refine ⟨m + n, (G.charts.ok x).add_mem hm hn, U ⊓ V, ⟨hu, hv⟩, ?_⟩
    intro y hy
    rw [map_add]
    change a y + b y = G.inc m y + G.inc n y
    rw [ha y hy.1, hb y hy.2]
  neg_mem' := by
    rintro a ⟨m, hm, U, hu, ha⟩
    refine ⟨-m, (G.charts.ok x).neg_mem hm, U, hu, ?_⟩
    intro y hy
    rw [map_neg]
    exact congrArg Neg.neg (ha y hy)

theorem vanish_open (x : X) (a : G.C0) (h : a ∈ G.vanish x) :
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, a ∈ G.vanish y := by
  obtain ⟨m, hm, V, hv, ha⟩ := h
  obtain ⟨W, hw, hn⟩ := G.charts.persist x m hm
  exact ⟨W ⊓ V, ⟨hw, hv⟩, fun y hy => ⟨m, hn y hy.1, V, hy.2, ha⟩⟩

theorem vanish_iff (U : Opens X) (a : G.C0) :
    (∀ x ∈ U, a ∈ G.vanish x) ↔
      ∃ m : (x : X) → G.E x, (∀ x ∈ U, m ∈ G.charts.ok x) ∧
        ∀ x ∈ U, a x = G.inc m x := by
  constructor
  · intro h
    let m : (x : X) → G.E x := fun x => a x 1
    have read (n : (x : X) → G.E x) (y : X) (e : a y = G.inc n y) : n y = m y := by
      change n y = a y 1
      rw [e, G.inc_one]
    refine ⟨m, ?_, ?_⟩
    · intro x hx
      obtain ⟨n, hn, V, hv, ha⟩ := h x hx
      exact G.charts.locality x n m hn V hv (fun y hy => read n y (ha y hy))
    · intro x hx
      obtain ⟨n, hn, V, hv, ha⟩ := h x hx
      have e := read n x (ha x hv)
      change a x = G.jet x (m x)
      rw [← e]
      exact ha x hv
  · rintro ⟨m, hm, ha⟩ x hx
    exact ⟨m, hm x hx, U, hx, ha⟩

/-- Discontinuous sections of the stalkwise cokernel of G → I⁰. -/
abbrev C1 := (x : X) → G.C0 ⧸ G.vanish x

def d0 : G.C0 →+ G.C1 where
  toFun a x := QuotientAddGroup.mk' (G.vanish x) a
  map_zero' := by
    funext x
    exact map_zero (QuotientAddGroup.mk' (G.vanish x))
  map_add' := by
    intro a b
    funext x
    exact map_add (QuotientAddGroup.mk' (G.vanish x)) a b

/-- Exactness at I⁰ on every open. -/
theorem exactAtZero (U : Opens X) (a : G.C0) :
    (∀ x ∈ U, G.d0 a x = 0) ↔
      ∃ m : (x : X) → G.E x, (∀ x ∈ U, m ∈ G.charts.ok x) ∧
        ∀ x ∈ U, a x = G.inc m x := by
  rw [← G.vanish_iff U a]
  constructor
  · intro h x hx
    exact (quotient_zero (G.vanish x) a).mp (h x hx)
  · intro h x hx
    exact (quotient_zero (G.vanish x) a).mpr (h x hx)

/-- Boundaries on U have a single degree-zero lift on U. -/
def boundaries (U : Opens X) : AddSubgroup G.C1 where
  carrier := {z | ∃ a : G.C0, ∀ x ∈ U, z x = G.d0 a x}
  zero_mem' := by
    refine ⟨0, ?_⟩
    intro x hx
    rw [map_zero]
  add_mem' := by
    rintro z w ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    intro x hx
    rw [map_add]
    change z x + w x = G.d0 a x + G.d0 b x
    rw [ha x hx, hb x hx]
  neg_mem' := by
    rintro z ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    intro x hx
    rw [map_neg]
    exact congrArg Neg.neg (ha x hx)

theorem boundaries_res {U V : Opens X} (i : U ≤ V) : G.boundaries V ≤ G.boundaries U := by
  rintro z ⟨a, ha⟩
  exact ⟨a, fun x hx => ha x (i hx)⟩

def imageGerm (x : X) : AddSubgroup G.C1 :=
  around G.boundaries G.boundaries_res x

/-- The étalé space of the cokernel sheaf. Local lifts give its
sections, and the openness of the kernel gives separation. -/
def cokernelCharts : Etale X (fun x => G.C0 ⧸ G.vanish x) where
  ok := G.imageGerm
  locality := by
    rintro x a b ⟨U, hu, c, hc⟩ V hv hab
    refine ⟨U ⊓ V, ⟨hu, hv⟩, c, ?_⟩
    intro y hy
    exact (hab y hy.2).symm.trans (hc y hy.1)
  persist := by
    rintro x a ⟨U, hu, h⟩
    exact ⟨U, hu, fun y hy => ⟨U, hy, h⟩⟩
  representative := by
    intro x v
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (G.vanish x) v
    exact ⟨G.d0 a, ⟨⊤, by trivial, a, fun _ _ => rfl⟩, ha⟩
  separated := by
    rintro x z ⟨U, hu, a, ha⟩ hz
    have h : a ∈ G.vanish x :=
      (quotient_zero (G.vanish x) a).mp ((ha x hu).symm.trans hz)
    obtain ⟨V, hv, hV⟩ := G.vanish_open x a h
    refine ⟨U ⊓ V, ⟨hu, hv⟩, ?_⟩
    intro y hy
    exact (ha y hy.1).trans ((quotient_zero (G.vanish y) a).mpr (hV y hy.2))

abbrev C2 := (x : X) → G.C1 ⧸ G.imageGerm x

def d1 : G.C1 →+ G.C2 where
  toFun z x := QuotientAddGroup.mk' (G.imageGerm x) z
  map_zero' := by
    funext x
    exact map_zero (QuotientAddGroup.mk' (G.imageGerm x))
  map_add' := by
    intro z w
    funext x
    exact map_add (QuotientAddGroup.mk' (G.imageGerm x)) z w

def cycles (U : Opens X) : AddSubgroup G.C1 where
  carrier := {z | ∀ x ∈ U, G.d1 z x = 0}
  zero_mem' := by
    intro x hx
    exact (quotient_zero (G.imageGerm x) (0 : G.C1)).mpr (G.imageGerm x).zero_mem
  add_mem' := by
    intro z w hz hw x hx
    exact (quotient_zero (G.imageGerm x) (z + w)).mpr
      ((G.imageGerm x).add_mem
        ((quotient_zero (G.imageGerm x) z).mp (hz x hx))
        ((quotient_zero (G.imageGerm x) w).mp (hw x hx)))
  neg_mem' := by
    intro z hz x hx
    exact (quotient_zero (G.imageGerm x) (-z)).mpr
      ((G.imageGerm x).neg_mem ((quotient_zero (G.imageGerm x) z).mp (hz x hx)))

/-- The kernel of d¹ is the sheaf image of d⁰. Thus the cokernel of
the injective embedding is represented by these cycles. -/
theorem exactAtOne (U : Opens X) (z : G.C1) :
    z ∈ G.cycles U ↔ ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧
      ∃ a : G.C0, ∀ y ∈ W, z y = G.d0 a y := by
  constructor
  · intro h x hx
    exact (quotient_zero (G.imageGerm x) z).mp (h x hx)
  · intro h x hx
    exact (quotient_zero (G.imageGerm x) z).mpr (h x hx)

theorem cycles_cokernel (U : Opens X) (z : G.C1) :
    z ∈ G.cycles U ↔ ∀ x ∈ U, z ∈ G.cokernelCharts.ok x :=
  G.exactAtOne U z

theorem d_squared (a : G.C0) : G.d1 (G.d0 a) = 0 := by
  funext x
  exact (quotient_zero (G.imageGerm x) (G.d0 a)).mpr
    ⟨⊤, by trivial, a, fun _ _ => rfl⟩

/-- The degree-one portion of the resolution on every open. -/
def complex : Family X G.C1 where
  obj U :=
    { Z := G.cycles U
      B := G.boundaries U
      inclusion := by
        intro z hz
        apply (G.exactAtOne U z).mpr
        intro x hx
        exact ⟨U, hx, hz⟩ }
  rz := by
    intro U V i z hz x hx
    exact hz x (i hx)
  rb := by
    intro U V i
    exact G.boundaries_res i

/-- H¹(U,G|U) computed by the injective embedding and its cokernel.
The preceding exactness lemmas identify the numerator with sections of
the cokernel and the denominator with the image of sections of I⁰. -/
abbrev H1 (U : Opens X) := G.complex.H U

theorem class_eq_iff (U : Opens X) (z w : G.C1)
    (hz : z ∈ G.cycles U) (hw : w ∈ G.cycles U) :
    (G.complex.obj U).cl z hz = (G.complex.obj U).cl w hw ↔
      ∃ a : G.C0, ∀ x ∈ U, z x - w x = G.d0 a x :=
  (G.complex.obj U).cl_eq

variable {H : Coeff O}

/-- The comparison of the functorial coinduced embeddings. -/
def mapZero (φ : SheafMap G H) : G.C0 →+ H.C0 where
  toFun a x := (φ.app x).comp (a x)
  map_zero' := by
    funext x
    apply LinearMap.ext
    intro r
    exact map_zero (φ.app x)
  map_add' := by
    intro a b
    funext x
    apply LinearMap.ext
    intro r
    exact map_add (φ.app x) (a x r) (b x r)

theorem mapZero_inc (φ : SheafMap G H) (m : (x : X) → G.E x) :
    G.mapZero φ (G.inc m) = H.inc (fun x => φ.app x (m x)) := by
  funext x
  apply LinearMap.ext
  intro r
  exact φ.lin x r (m x)

theorem mapZero_vanish (φ : SheafMap G H) (x : X) (a : G.C0)
    (h : a ∈ G.vanish x) : G.mapZero φ a ∈ H.vanish x := by
  obtain ⟨m, hm, U, hx, ha⟩ := h
  refine ⟨fun y => φ.app y (m y), φ.reg x m hm, U, hx, ?_⟩
  intro y hy
  apply LinearMap.ext
  intro r
  change φ.app y (a y r) = r • φ.app y (m y)
  rw [ha y hy]
  exact φ.lin y r (m y)

private def rightMultiplication (O : Rings X) (x : X) (r : O.R x) :
    O.R x →ₗ[ℂ] O.R x where
  toFun t := t * r
  map_add' a b := add_mul a b r
  map_smul' c a := smul_mul_assoc c a r

def scalarZero (r : (x : X) → O.R x) : G.C0 →+ G.C0 where
  toFun a x := (a x).comp (rightMultiplication O x (r x))
  map_zero' := by
    funext x
    apply LinearMap.ext
    intro t
    rfl
  map_add' := by
    intro a b
    funext x
    apply LinearMap.ext
    intro t
    rfl

theorem scalarZero_vanish (r : (x : X) → O.R x) (x : X)
    (hr : r ∈ O.charts.ok x) (a : G.C0) (h : a ∈ G.vanish x) :
    G.scalarZero r a ∈ G.vanish x := by
  obtain ⟨m, hm, U, hx, ha⟩ := h
  refine ⟨fun y => r y • m y, G.times x r m hr hm, U, hx, ?_⟩
  intro y hy
  apply LinearMap.ext
  intro t
  change a y (t * r y) = t • (r y • m y)
  rw [ha y hy]
  exact mul_smul t (r y) (m y)

/-- The induced map of the stalkwise cokernels over W. Values outside
W have no effect on sections over subopens of W. -/
def liftAt (W : Opens X) (L : G.C0 →+ H.C0)
    (h : ∀ x ∈ W, ∀ a, a ∈ G.vanish x → L a ∈ H.vanish x) (x : X) :
    (G.C0 ⧸ G.vanish x) →+ (H.C0 ⧸ H.vanish x) := by
  classical
  exact if hx : x ∈ W then
    QuotientAddGroup.map (G.vanish x) (H.vanish x) L (by
      intro a ha
      exact h x hx a ha)
  else 0

def liftOne (W : Opens X) (L : G.C0 →+ H.C0)
    (h : ∀ x ∈ W, ∀ a, a ∈ G.vanish x → L a ∈ H.vanish x) : G.C1 →+ H.C1 where
  toFun z x := G.liftAt W L h x (z x)
  map_zero' := by
    funext x
    exact map_zero (G.liftAt W L h x)
  map_add' := by
    intro z w
    funext x
    exact map_add (G.liftAt W L h x) (z x) (w x)

theorem liftOne_d0 (W : Opens X) (L : G.C0 →+ H.C0)
    (h : ∀ x ∈ W, ∀ a, a ∈ G.vanish x → L a ∈ H.vanish x)
    (a : G.C0) (x : X) (hx : x ∈ W) :
    G.liftOne W L h (G.d0 a) x = H.d0 (L a) x := by
  change G.liftAt W L h x (G.d0 a x) = H.d0 (L a) x
  unfold liftAt
  rw [dite_eq_left hx]
  rfl

theorem liftOne_boundaries (W : Opens X) (L : G.C0 →+ H.C0)
    (h : ∀ x ∈ W, ∀ a, a ∈ G.vanish x → L a ∈ H.vanish x)
    {U : Opens X} (i : U ≤ W) (z : G.C1) (hz : z ∈ G.boundaries U) :
    G.liftOne W L h z ∈ H.boundaries U := by
  obtain ⟨a, ha⟩ := hz
  refine ⟨L a, ?_⟩
  intro x hx
  change G.liftAt W L h x (z x) = _
  rw [ha x hx]
  exact G.liftOne_d0 W L h a x (i hx)

def induce (W : Opens X) (L : G.C0 →+ H.C0)
    (h : ∀ x ∈ W, ∀ a, a ∈ G.vanish x → L a ∈ H.vanish x) :
    Transform G.complex H.complex W where
  f := G.liftOne W L h
  z := by
    intro U i z hz
    apply (H.exactAtOne U _).mpr
    intro x hx
    obtain ⟨T, ht, hb⟩ := (G.exactAtOne U z).mp hz x hx
    refine ⟨T ⊓ W, ⟨ht, i hx⟩, ?_⟩
    exact G.liftOne_boundaries W L h (inf_le_right : T ⊓ W ≤ W) z
      (G.boundaries_res inf_le_left hb)
  b := by
    intro U i z hz
    exact G.liftOne_boundaries W L h i z hz

end Coeff

end NzLean.HolomorphicConnections.LerayEdge
end
