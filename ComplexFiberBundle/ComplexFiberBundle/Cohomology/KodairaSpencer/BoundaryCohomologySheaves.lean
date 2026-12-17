import ComplexFiberBundle.Cohomology.KodairaSpencer.LerayEdgeSheafification
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ChartedSpace

noncomputable section

open Filter TopologicalSpace
open scoped Topology
open NzLean.HolomorphicConnections.LerayEdge

namespace NzLean.HolomorphicConnections.DirectImageBoundaryOnOpenSets

/-
Extension classes, proof of Lemma 3.6, line 1228.
This is the local connecting-morphism calculation for the tangent extension.

We use the cycle, boundary and stalk constructions of LerayEdgeSheafification.
For sheaves of holomorphic sections the first embedding into a product of
skyscrapers uses the actual fiber values. Subsequent terms use the stalks
of the cokernels. These discontinuous-section terms are flabby on every
open, so the same resolution computes sections over inverse images and
the higher direct image. The connecting convention is i(z) = d(b) for
a lift b. The two connecting maps below use independently chosen lifts.
-/

universe u

section Quotients

variable {A I : Type u} [AddCommGroup A]

theorem mkKer (N : AddSubgroup A) (a : A) :
    QuotientAddGroup.mk' N a = 0 ↔ a ∈ N := by
  change (a : A ⧸ N) = 0 ↔ a ∈ N
  apply QuotientAddGroup.eq_zero_iff

def residue (N : I → AddSubgroup A) : A →+ ((x : I) → A ⧸ N x) where
  toFun a x := QuotientAddGroup.mk' (N x) a
  map_zero' := by
    funext x
    exact map_zero (QuotientAddGroup.mk' (N x))
  map_add' a b := by
    funext x
    exact map_add (QuotientAddGroup.mk' (N x)) a b

theorem residue_eq (N : I → AddSubgroup A) (x : I) (a b : A) :
    residue N a x = residue N b x ↔ a - b ∈ N x := by
  change QuotientAddGroup.mk' (N x) a = QuotientAddGroup.mk' (N x) b ↔ _
  rw [← sub_eq_zero, ← map_sub]
  exact mkKer (N x) (a - b)

theorem classCriterion (D : Stage A) (z w : A) (hz : z ∈ D.Z) (hw : w ∈ D.Z) :
    D.cl z hz = D.cl w hw ↔ z - w ∈ D.B := by
  let q := QuotientAddGroup.mk' (D.B.comap D.Z.subtype)
  change q ⟨z,hz⟩ = q ⟨w,hw⟩ ↔ _
  rw [← sub_eq_zero, ← map_sub]
  exact mkKer (D.B.comap D.Z.subtype) (⟨z,hz⟩ - ⟨w,hw⟩)

theorem sameClass (D : Stage A) (z w : A) (hz : z ∈ D.Z) (hw : w ∈ D.Z)
    (h : z - w ∈ D.B) : D.cl z hz = D.cl w hw :=
  (classCriterion D z w hz hw).mpr h

theorem classZero (D : Stage A) : D.cl 0 D.Z.zero_mem = 0 := by
  exact map_zero (QuotientAddGroup.mk' (D.B.comap D.Z.subtype))

theorem classAdd (D : Stage A) (z w : A) (hz : z ∈ D.Z) (hw : w ∈ D.Z) :
    D.cl (z + w) (D.Z.add_mem hz hw) = D.cl z hz + D.cl w hw := by
  let q := QuotientAddGroup.mk' (D.B.comap D.Z.subtype)
  exact map_add q ⟨z,hz⟩ ⟨w,hw⟩

theorem classNeg (D : Stage A) (z : A) (hz : z ∈ D.Z) :
    D.cl (-z) (D.Z.neg_mem hz) = -D.cl z hz := by
  let q := QuotientAddGroup.mk' (D.B.comap D.Z.subtype)
  exact map_neg q ⟨z,hz⟩

end Quotients

section Resolution

variable {X A : Type u} [TopologicalSpace X] [AddCommGroup A]

/-- Restriction of a product of skyscrapers is surjective. -/
theorem extendValues (U : Opens X) (D : X → Type u) [∀ x, Zero (D x)]
    (a : (x : ↥U) → D x.1) :
    ∃ b : (x : X) → D x, ∀ x : ↥U, b x.1 = a x := by
  classical
  refine ⟨fun x => if h : x ∈ U then a ⟨x,h⟩ else 0, ?_⟩
  intro x
  exact dite_eq_left x.2

variable (G : X → AddSubgroup (X → A))

/-- G x consists of the families regular on a neighborhood of x.
Sections are represented by their extension by zero off the open. -/
def sections (U : Opens X) : AddSubgroup (X → A) where
  carrier := {a | (∀ x ∈ U, a ∈ G x) ∧ ∀ x ∉ U, a x = 0}
  zero_mem' := ⟨fun x _ => (G x).zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => (G x).add_mem (ha.1 x hx) (hb.1 x hx), ?_⟩
    intro x hx
    change a x + b x = 0
    rw [ha.2 x hx, hb.2 x hx, zero_add]
  neg_mem' := by
    intro a ha
    refine ⟨fun x hx => (G x).neg_mem (ha.1 x hx), ?_⟩
    intro x hx
    change -a x = 0
    rw [ha.2 x hx, neg_zero]

/-- The first cokernel stalk is the quotient of arbitrary families by
families regular near the point. Its discontinuous sections form I¹. -/
abbrev Cochains := (x : X) → (X → A) ⧸ G x

theorem degreeZeroKernel (U : Opens X) (a : X → A) :
    (∀ x ∈ U, residue G a x = 0) ↔ ∀ x ∈ U, a ∈ G x := by
  constructor
  · exact fun h x hx => (mkKer (G x) a).mp (h x hx)
  · exact fun h x hx => (mkKer (G x) a).mpr (h x hx)

/-- A boundary has one primitive over the whole open. -/
def B1 (U : Opens X) : AddSubgroup (Cochains G) where
  carrier := {z | ∃ a : X → A, ∀ x ∈ U, z x = residue G a x}
  zero_mem' := by
    refine ⟨0, ?_⟩
    intro x hx
    exact (congrFun (map_zero (residue G)) x).symm
  add_mem' := by
    rintro z w ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a + b, ?_⟩
    intro x hx
    rw [map_add]
    change z x + w x = residue G a x + residue G b x
    rw [ha x hx, hb x hx]
  neg_mem' := by
    rintro z ⟨a,ha⟩
    refine ⟨-a, ?_⟩
    intro x hx
    rw [map_neg]
    exact congrArg Neg.neg (ha x hx)

theorem B1_res {U V : Opens X} (i : U ≤ V) : B1 G V ≤ B1 G U := by
  rintro z ⟨a,ha⟩
  exact ⟨a, fun x hx => ha x (i hx)⟩

def localImage (x : X) : AddSubgroup (Cochains G) :=
  around (B1 G) (B1_res G) x

/-- A cycle has a primitive locally at every point. -/
def Z1 (U : Opens X) : AddSubgroup (Cochains G) where
  carrier := {z | ∀ x ∈ U, z ∈ localImage G x}
  zero_mem' := fun x _ => (localImage G x).zero_mem
  add_mem' := by
    intro z w hz hw x hx
    exact (localImage G x).add_mem (hz x hx) (hw x hx)
  neg_mem' := by
    intro z hz x hx
    exact (localImage G x).neg_mem (hz x hx)

/-- The next differential is passage to the next cokernel stalks. -/
theorem degreeOneKernel (U : Opens X) (z : Cochains G) :
    z ∈ Z1 G U ↔ ∀ x ∈ U, residue (localImage G) z x = 0 := by
  constructor
  · exact fun h x hx => (mkKer (localImage G x) z).mpr (h x hx)
  · exact fun h x hx => (mkKer (localImage G x) z).mp (h x hx)

def resolution : Family X (Cochains G) where
  obj U :=
    { Z := Z1 G U
      B := B1 G U
      inclusion := by
        intro z hz x hx
        exact ⟨U,hx,hz⟩ }
  rz := by
    intro U V i z hz x hx
    exact hz x (i hx)
  rb := B1_res G

end Resolution

section CohomologySheaf

variable {S A : Type u} [TopologicalSpace S] [AddCommGroup A]
  (P : Family S A)

/-- Passage from the cohomology of sections to the cohomology of
the stalk complex, using the same representative. -/
def germMap (V : Opens S) (s : S) (hs : s ∈ V) :
    P.H V →+ (P.fiber s).H :=
  (P.obj V).send (P.fiber s) (AddMonoidHom.id A)
    (fun _ h => ⟨V,hs,h⟩) (fun _ h => ⟨V,hs,h⟩)

theorem germMap_res {U V : Opens S} (i : U ≤ V) (s : S) (hs : s ∈ U)
    (a : P.H V) :
    germMap P U s hs (P.res i a) = germMap P V s (i hs) a := by
  obtain ⟨z,hz,rfl⟩ := (P.obj V).representative a
  rfl

/-- Equality in the stalk quotient is precisely equality of restrictions
on some common neighborhood. -/
theorem germMap_eq_iff {U V : Opens S} (s : S) (hu : s ∈ U) (hv : s ∈ V)
    (a : P.H U) (b : P.H V) :
    germMap P U s hu a = germMap P V s hv b ↔
      ∃ W : Opens S, s ∈ W ∧ ∃ (i : W ≤ U) (j : W ≤ V),
        P.res i a = P.res j b := by
  constructor
  · obtain ⟨z,hz,rfl⟩ := (P.obj U).representative a
    obtain ⟨w,hw,rfl⟩ := (P.obj V).representative b
    intro h
    have d : z - w ∈ (P.fiber s).B :=
      (classCriterion (P.fiber s) z w ⟨U,hu,hz⟩ ⟨V,hv,hw⟩).mp h
    obtain ⟨T,ht,hd⟩ := d
    let W := (U ⊓ V) ⊓ T
    have l : W ≤ U ⊓ V := inf_le_left
    have i : W ≤ U := le_trans l inf_le_left
    have j : W ≤ V := le_trans l inf_le_right
    have k : W ≤ T := inf_le_right
    exact ⟨W,⟨⟨hu,hv⟩,ht⟩,i,j,sameClass (P.obj W) z w
      (P.rz i hz) (P.rz j hw) (P.rb k hd)⟩
  · rintro ⟨W,hw,i,j,e⟩
    exact (germMap_res P i s hw a).symm.trans
      ((congrArg (germMap P W s hw) e).trans (germMap_res P j s hw b))

/-- Sections of the cohomology sheaf are families of stalk classes
locally represented by a single cycle of the complex. -/
def cohomSections (V : Opens S) :
    AddSubgroup ((s : ↥V) → (P.fiber s.1).H) where
  carrier := {t | ∀ s : ↥V, ∃ U : Opens S, s.1 ∈ U ∧
    ∃ (z : A) (hz : z ∈ (P.obj U).Z),
      ∀ (r : ↥V) (hr : r.1 ∈ U), t r = (P.fiber r.1).cl z ⟨U,hr,hz⟩}
  zero_mem' := by
    intro s
    refine ⟨V,s.2,0,(P.obj V).Z.zero_mem,?_⟩
    intro r hr
    exact (classZero (P.fiber r.1)).symm
  add_mem' := by
    intro t v ht hv s
    obtain ⟨U,hu,z,hz,ha⟩ := ht s
    obtain ⟨W,hw,w,hw',hb⟩ := hv s
    have i : U ⊓ W ≤ U := inf_le_left
    have j : U ⊓ W ≤ W := inf_le_right
    have h := (P.obj (U ⊓ W)).Z.add_mem (P.rz i hz) (P.rz j hw')
    refine ⟨U ⊓ W,⟨hu,hw⟩,z + w,h,?_⟩
    intro r hr
    refine Eq.trans ?_ (classAdd (P.fiber r.1) z w
      ⟨U,hr.1,hz⟩ ⟨W,hr.2,hw'⟩).symm
    change t r + v r = _
    rw [ha r hr.1, hb r hr.2]
  neg_mem' := by
    intro t ht s
    obtain ⟨U,hu,z,hz,ha⟩ := ht s
    refine ⟨U,hu,-z,(P.obj U).Z.neg_mem hz,?_⟩
    intro r hr
    exact (congrArg Neg.neg (ha r hr)).trans
      (classNeg (P.fiber r.1) z ⟨U,hr,hz⟩).symm

/-- A pointwise family which is locally a section is a section.
Thus compatible families glue by their common pointwise values. -/
theorem cohom_local (V : Opens S) (t : (s : ↥V) → (P.fiber s.1).H)
    (h : ∀ s : ↥V, ∃ U : Opens S, s.1 ∈ U ∧
      ∃ (i : U ≤ V) (u : ↥(cohomSections P U)),
        ∀ r : ↥U, t ⟨r.1,i r.2⟩ = u.1 r) :
    t ∈ cohomSections P V := by
  intro s
  obtain ⟨U,hs,i,u,hu⟩ := h s
  obtain ⟨W,hw,z,hz,he⟩ := u.2 ⟨s.1,hs⟩
  have j : U ⊓ W ≤ W := inf_le_right
  refine ⟨U ⊓ W,⟨hs,hw⟩,z,P.rz j hz,?_⟩
  intro r hr
  exact (hu ⟨r.1,hr.1⟩).trans (he ⟨r.1,hr.1⟩ hr.2)

/-- The canonical associated-sheaf map on an open. -/
def sheafUnit (V : Opens S) : P.H V →+ ↥(cohomSections P V) where
  toFun a := ⟨fun s => germMap P V s.1 s.2 a, by
    obtain ⟨z,hz,rfl⟩ := (P.obj V).representative a
    intro s
    exact ⟨V,s.2,z,hz,fun _ _ => rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    funext s
    exact map_zero (germMap P V s.1 s.2)
  map_add' := by
    intro a b
    apply Subtype.ext
    funext s
    exact map_add (germMap P V s.1 s.2) a b

/-- Every section of the associated sheaf locally comes from a class
of the original presheaf. Together with germMap_eq_iff this describes
the sheafification by locally represented germs. -/
theorem sheafUnit_local (V : Opens S) (t : ↥(cohomSections P V)) (s : ↥V) :
    ∃ U : Opens S, s.1 ∈ U ∧ ∃ (i : U ≤ V) (a : P.H U),
      ∀ r : ↥U, t.1 ⟨r.1,i r.2⟩ = (sheafUnit P U a).1 r := by
  obtain ⟨W,hs,z,hz,h⟩ := t.2 s
  have i : V ⊓ W ≤ V := inf_le_left
  have j : V ⊓ W ≤ W := inf_le_right
  refine ⟨V ⊓ W,⟨s.2,hs⟩,i,(P.obj (V ⊓ W)).cl z (P.rz j hz),?_⟩
  intro r
  exact h ⟨r.1,i r.2⟩ (j r.2)

end CohomologySheaf

/-- The differential in adapted coordinates on discontinuous sections. -/
def pr0 (X B W : Type u) [AddCommGroup B] [AddCommGroup W] :
    (X → B × W) →+ (X → B) where
  toFun t x := (t x).1
  map_zero' := rfl
  map_add' := by
    intro a b
    rfl

def incl0 (X B W : Type u) [AddCommGroup B] [AddCommGroup W] :
    (X → W) →+ (X → B × W) where
  toFun t x := (0,t x)
  map_zero' := rfl
  map_add' := by
    intro a b
    funext x
    exact Prod.ext (zero_add (0 : B)).symm rfl

/-- Exactness of the degree-zero sequence of discontinuous sections. -/
theorem projectionKernel {X B W : Type u} [AddCommGroup B] [AddCommGroup W]
    (a : X → B × W) :
    pr0 X B W a = 0 ↔ ∃ w : X → W, incl0 X B W w = a := by
  constructor
  · intro h
    refine ⟨fun x => (a x).2,?_⟩
    funext x
    have hx : (a x).1 = 0 := congrFun h x
    exact Prod.ext hx.symm rfl
  · rintro ⟨w,rfl⟩
    rfl

end NzLean.HolomorphicConnections.DirectImageBoundaryOnOpenSets
end
