import ComplexFiberBundle.Cohomology.Sheaves.BaseHolomorphicScalarRing
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.Functors

/-! # Holomorphic functions and sheaves of modules of regular sections -/

noncomputable section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.HolomorphicFrames

universe u
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (Y : TopCat.{u}) [ChartedSpace E Y]

/-- Holomorphy of a scalar function on an open is a local predicate. -/
def scalarLocalPredicate : TopCat.LocalPredicate (X := Y) (fun _ => ℂ) where
  pred {O} a := ScalarRegular (B := E) O a
  res {D O} i a ha x := by
    obtain ⟨g, hg, J, hx, hJ, he⟩ := ha (i x)
    exact ⟨g, hg, D ⊓ J, ⟨x.property, hx⟩, inf_le_left,
      fun y => he ⟨y.val, y.property.2⟩⟩
  locality {O} a h x := by
    obtain ⟨J, hx, i, hJ⟩ := h x
    obtain ⟨g, hg, D, hd, inc, he⟩ := hJ ⟨x.val, hx⟩
    exact ⟨g, hg, D, hd, inc.trans i.le, he⟩

/-- The ring presheaf of holomorphic scalar functions with pointwise operations. -/
def scalarCommPresheaf : TopCat.Presheaf CommRingCat.{u} Y where
  obj O := CommRingCat.of (holomorphicScalars E O.unop)
  map i := CommRingCat.ofHom {
    toFun := fun a => ⟨fun x => a.val (i.unop x), (scalarLocalPredicate E Y).res i.unop a.val a.property⟩
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The usual structure sheaf of holomorphic functions on the complex manifold. -/
def scalarCommSheaf : TopCat.Sheaf CommRingCat.{u} Y :=
  ⟨scalarCommPresheaf E Y,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).2
      (TopCat.subpresheafToTypes.isSheaf (scalarLocalPredicate E Y))⟩

/-- The same structure sheaf with the ring target required by `SheafOfModules`. -/
abbrev scalarRingSheaf : TopCat.Sheaf RingCat.{u} Y :=
  (sheafCompose (Opens.grothendieckTopology Y) (forget₂ CommRingCat.{u} RingCat.{u})).obj
    (scalarCommSheaf E Y)

variable {Y} {X : TopCat.{u}} (p : X ⟶ Y) {F : X → Type u}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] (P : TangentSheaves.RegularSections F)

/-- Closure under multiplication by pullbacks of holomorphic functions.
For the identity map this is the usual pointwise module condition. -/
abbrev StableUnderScalars : Prop :=
  ∀ (O : Opens Y) (a : holomorphicScalars E O) (s : P.sections ((Opens.map p).obj O)),
    P.pred (U := (Opens.map p).obj O) (fun x => a.val ⟨p x.val, x.property⟩ • s.val x)

variable (closed : StableUnderScalars E p P)

/-- The direct image of the regular sections as a sheaf of modules over the holomorphic
structure sheaf. Its sections on an open are the original sections on the inverse image. -/
def regularModuleSheaf : SheafOfModules.{u} (scalarRingSheaf E Y) := by
  let A := (TopCat.Sheaf.pushforward AddCommGrpCat p).obj P.sheaf
  letI (O : (Opens Y)ᵒᵖ) : Module ((scalarRingSheaf E Y).obj.obj O) (A.obj.obj O) :=
    sectionModule p P O.unop (closed O.unop)
  exact ⟨PresheafOfModules.ofPresheaf A.obj (by intros; rfl), A.property⟩

/-- Forgetting the scalar action recovers the original direct image of additive sheaves. -/
theorem regularModuleSheaf_forget :
    (SheafOfModules.toSheaf (scalarRingSheaf E Y)).obj (regularModuleSheaf E p P closed) =
      (TopCat.Sheaf.pushforward AddCommGrpCat p).obj P.sheaf := rfl

/-- With the identity base map, forgetting the module structure recovers the original sheaf. -/
theorem regularModuleSheaf_id_forget {F : Y → Type u}
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] (Q : TangentSheaves.RegularSections F)
    (hQ : StableUnderScalars E (𝟙 Y) Q) :
    (SheafOfModules.toSheaf (scalarRingSheaf E Y)).obj (regularModuleSheaf E (𝟙 Y) Q hQ) =
      Q.sheaf := rfl

end NonlinearHodge.PaperGeometry.HolomorphicFrames
