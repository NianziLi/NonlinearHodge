import ComplexFiberBundle.Geometry.Suspension.SuspensionMaps
import ComplexFiberBundle.Geometry.Suspension.SuspensionRepresentation
import Mathlib.Topology.LocallyConstant.Basic

/-! # Holomorphic morphisms in flat product charts of suspension quotients -/

noncomputable section
open CategoryTheory Set
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {Γ E : Type u} [Group Γ] [MulAction Γ E] [TopologicalSpace E]

/-- A suspension object carries its defining representation. Its morphisms
below are maps between the diagonal quotient spaces of the presentations. -/
structure FlatSuspension (Γ E : Type u) [Group Γ] where
  representation : Action ComplexManifold.{u} Γ

namespace FlatSuspension

variable (X Y Z : FlatSuspension Γ E)

abbrev Space :=
  letI := actionOnPoints X.representation
  Total Γ E X.representation.V.carrier

def point (e : E) (y : X.representation.V.carrier) : X.Space :=
  letI := actionOnPoints X.representation
  quotientMap (e,y)

omit [TopologicalSpace E] in
theorem point_translate (a : Γ) (e : E) (y : X.representation.V.carrier) :
    X.point (a • e) ((X.representation.ρ a).asHom.toFun y) = X.point e y := by
  letI := actionOnPoints X.representation
  exact Quotient.sound ⟨a,rfl⟩

omit [TopologicalSpace E] in
theorem point_injective (free : ∀ (e : E) (a : Γ), a • e = e → a = 1) (e : E) :
    Function.Injective (X.point e) := by
  letI := actionOnPoints X.representation
  intro y z eq
  obtain ⟨a, h⟩ := Quotient.exact eq
  change a • (e,z) = (e,y) at h
  obtain rfl := free e a (congrArg Prod.fst h)
  exact (congrArg Prod.snd ((one_smul _ _).symm.trans h)).symm

/-- In flat product coordinates a structure-preserving map over the base
has the form (e,y) ↦ (e,h(y)) for one holomorphic h on each open patch. -/
structure Hom where
  toFun : X.Space → Y.Space
  localProduct : ∀ a : E, ∃ U : Set E, IsOpen U ∧ a ∈ U ∧
    ∃ h : X.representation.V ⟶ Y.representation.V,
      ∀ b ∈ U, ∀ y, toFun (X.point b y) = Y.point b (h.toFun y)

@[ext] theorem Hom.ext {f g : X.Hom Y} (h : ∀ z, f.toFun z = g.toFun z) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def identity : X.Hom X :=
  ⟨id, fun _ => ⟨univ,isOpen_univ,trivial,𝟙 _,fun _ _ _ => rfl⟩⟩

def compose (f : X.Hom Y) (g : Y.Hom Z) : X.Hom Z where
  toFun := g.toFun ∘ f.toFun
  localProduct a := by
    obtain ⟨U,hU,ha,h,hh⟩ := f.localProduct a
    obtain ⟨V,hV,hb,k,hk⟩ := g.localProduct a
    exact ⟨U ∩ V, hU.inter hV, ⟨ha,hb⟩, h ≫ k,
      fun b hb y => (congrArg g.toFun (hh b hb.1 y)).trans (hk b hb.2 _)⟩

instance : Category (FlatSuspension Γ E) where
  Hom := Hom
  id := identity
  comp := compose _ _ _
  id_comp _ := Hom.ext _ _ (fun _ => rfl)
  comp_id _ := Hom.ext _ _ (fun _ => rfl)
  assoc _ _ _ := Hom.ext _ _ (fun _ => rfl)

variable {X Y Z}

def ofEquivariant (h : X.representation ⟶ Y.representation) : X ⟶ Y := by
  letI := actionOnPoints X.representation
  letI := actionOnPoints Y.representation
  have eqv (a : Γ) (y : X.representation.V.carrier) : h.hom.toFun (a • y) = a • h.hom.toFun y :=
    congrArg (fun f : X.representation.V ⟶ Y.representation.V => f.toFun y) (h.comm a)
  exact ⟨mapFiber h.hom.toFun eqv, fun _ => ⟨univ,isOpen_univ,trivial,h.hom,fun _ _ _ => rfl⟩⟩

variable (Γ E) in
/-- Descent of morphisms along the diagonal quotient. -/
def geometricSuspension : Action ComplexManifold.{u} Γ ⥤ FlatSuspension Γ E where
  obj M := ⟨M⟩
  map h := ofEquivariant h
  map_id _ := Hom.ext _ _ (fun z => Quotient.inductionOn z (fun _ => rfl))
  map_comp _ _ := Hom.ext _ _ (fun z => Quotient.inductionOn z (fun _ => rfl))

variable (free : ∀ (e : E) (a : Γ), a • e = e → a = 1)

include free

private theorem local_unique (f : X.Hom Y) {a : E}
    {h k : X.representation.V ⟶ Y.representation.V}
    (hh : ∀ y, f.toFun (X.point a y) = Y.point a (h.toFun y))
    (hk : ∀ y, f.toFun (X.point a y) = Y.point a (k.toFun y)) : h = k := by
  apply ComplexManifold.HolomorphicMap.ext
  intro y
  exact Y.point_injective free a ((hh y).symm.trans (hk y))

variable [connected : ConnectedSpace E]
include connected

/-- Connectedness of the cover forces all local fiber maps to be the same.
Deck invariance of the quotient then forces equivariance of this single map. -/
theorem exists_equivariant (f : X.Hom Y) :
    ∃ h : X.representation ⟶ Y.representation, ofEquivariant h = f := by
  choose U hU ha h hh using f.localProduct
  have lc : IsLocallyConstant h := (IsLocallyConstant.iff_exists_open h).mpr (fun a =>
    ⟨U a, hU a, ha a, fun b hb => local_unique free f (hh b b (ha b)) (hh a b hb)⟩)
  let x : E := Classical.arbitrary E
  let k := h x
  have hk (b : E) (y : X.representation.V.carrier) :
      f.toFun (X.point b y) = Y.point b (k.toFun y) := by
    rw [show k = h b from lc.apply_eq_of_preconnectedSpace x b]
    exact hh b b (ha b) y
  have eqv (a : Γ) (y : X.representation.V.carrier) :
      k.toFun ((X.representation.ρ a).asHom.toFun y) = (Y.representation.ρ a).asHom.toFun (k.toFun y) := by
    apply Y.point_injective free (a • x)
    rw [← hk, X.point_translate, hk, Y.point_translate]
  let m : X.representation ⟶ Y.representation :=
    ⟨k, fun a => ComplexManifold.HolomorphicMap.ext (eqv a)⟩
  refine ⟨m,Hom.ext _ _ ?_⟩
  intro z
  induction z using Quotient.inductionOn with
  | h v => exact (hk v.1 v.2).symm

/-- The descent functor is fully faithful for actual maps on quotient
total spaces satisfying the flat local product condition. -/
def fullyFaithfulGeometricSuspension : (geometricSuspension Γ E).FullyFaithful where
  preimage f := (exists_equivariant free f).choose
  map_preimage f := (exists_equivariant free f).choose_spec
  preimage_map {M N} h := by
    let X : FlatSuspension Γ E := ⟨M⟩
    let Y : FlatSuspension Γ E := ⟨N⟩
    let x := Classical.arbitrary E
    apply Action.Hom.ext
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    have e := (exists_equivariant (X := X) (Y := Y) free (ofEquivariant h)).choose_spec
    exact Y.point_injective free x (congrArg (fun k : X.Hom Y => k.toFun (X.point x y)) e)

/-- Every object of the suspension category has its given presentation. -/
def geometricSuspensionEquivalence : Action ComplexManifold.{u} Γ ≌ FlatSuspension Γ E := by
  let F := geometricSuspension Γ E
  let ff := fullyFaithfulGeometricSuspension free
  letI : F.Full := ff.full
  letI : F.Faithful := ff.faithful
  letI : F.EssSurj := ⟨fun X => ⟨X.representation, ⟨Iso.refl X⟩⟩⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence

end FlatSuspension
end NonlinearHodge.PaperGeometry.Suspension
