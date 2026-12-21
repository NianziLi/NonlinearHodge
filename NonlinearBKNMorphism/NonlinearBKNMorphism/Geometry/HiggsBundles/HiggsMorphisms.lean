import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! # Higgs morphisms and descent along local holomorphic sections (§5.22) -/

noncomputable section
open CategoryTheory Filter Set
open scoped Manifold Topology
namespace NonlinearHodge.PaperGeometry.HiggsMorphisms

universe u v
variable (S : ComplexManifold.{u})
local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)

abbrev Field (X : ComplexManifold.{u}) := (x : X.carrier) → TangentSpace J(X) x

/-- A holomorphic submersion with a vertical Higgs field. Holomorphicity
and commutation are tested on arbitrary open subsets of the base. -/
structure Object where
  total : ComplexManifold.{u}
  projection : ComplexManifold.HolomorphicMap total S
  surj : Function.Surjective projection
  submersive (x) : Function.Surjective (mfderiv J(total) J(S) projection x)
  theta (x) : TangentSpace J(S) (projection x) →L[ℂ] TangentSpace J(total) x
  vertical (x b) : mfderiv J(total) J(S) projection x (theta x b) = 0
  holomorphic (O : Set S.carrier) (hO : IsOpen O) (v : Field S)
    (hv : MDifferentiableOn J(S) J(S).tangent (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) O) :
    MDifferentiableOn J(total) J(total).tangent
      (fun x => (⟨x,theta x (v (projection x))⟩ : TangentBundle J(total) total.carrier))
      (projection ⁻¹' O)
  commutation (O : Set S.carrier) (hO : IsOpen O) (v w : Field S)
    (hv : MDifferentiableOn J(S) J(S).tangent (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) O)
    (hw : MDifferentiableOn J(S) J(S).tangent (fun s => (⟨s,w s⟩ : TangentBundle J(S) S.carrier)) O)
    (x) (hx : projection x ∈ O) :
    VectorField.mlieBracket J(total) (fun y => theta y (v (projection y)))
      (fun y => theta y (w (projection y))) x = 0

variable {S}
structure Hom (X Y : Object S) where
  map : ComplexManifold.HolomorphicMap X.total Y.total
  over (x) : Y.projection (map x) = X.projection x
  intertwines (x : X.total.carrier) (b : S.model) :
    mfderiv J(X.total) J(Y.total) map x (X.theta x b) = Y.theta (map x) b

@[ext] theorem Hom.ext {X Y : Object S} {f g : Hom X Y} (h : ∀ x, f.map x = g.map x) : f = g := by
  cases f; cases g
  congr 1
  exact ComplexManifold.HolomorphicMap.ext h

instance : Category (Object S) where
  Hom := Hom
  id X := {
    map := ⟨id,mdifferentiable_id⟩
    over := fun _ => rfl
    intertwines := by intro x b; change mfderiv _ _ id x _ = _; rw [mfderiv_id]; rfl }
  comp f g := {
    map := ⟨g.map ∘ f.map, g.map.holomorphic.comp f.map.holomorphic⟩
    over := fun x => (g.over _).trans (f.over _)
    intertwines := by
      intro x b
      change mfderiv _ _ (g.map ∘ f.map) x _ = _
      rw [mfderiv_comp_apply _ (g.map.holomorphic _) (f.map.holomorphic _), f.intertwines, g.intertwines]
      rfl }
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

/-- Differentiating equivariance along the orbit maps intertwines the
induced infinitesimal actions. The parameter may be a chart of any Lie group. -/
theorem differential_equivariance {H X Y : ComplexManifold.{u}}
    (a : H.carrier → X.carrier) (b : H.carrier → Y.carrier)
    (F : ComplexManifold.HolomorphicMap X Y) (equivariant : F ∘ a = b)
    (e : H.carrier) (ha : MDifferentiableAt J(H) J(X) a e) (v : H.model) :
    mfderiv J(X) J(Y) F (a e) (mfderiv J(H) J(X) a e v) = mfderiv J(H) J(Y) b e v := by
  subst b
  exact (mfderiv_comp_apply e (F.holomorphic _) ha v).symm

/-- Charts of a cover used for descent. A surjective local biholomorphism
supplies a holomorphic right inverse as a germ at every point. -/
structure LocalSections (U X : ComplexManifold.{u}) (q : U.carrier → X.carrier) : Prop where
  sectionAt (x : X.carrier) : ∃ s : X.carrier → U.carrier,
    MDifferentiableAt J(X) J(U) s x ∧ q ∘ s =ᶠ[𝓝 x] id

theorem holomorphic_of_lift {U X Y : ComplexManifold.{u}} (q : U.carrier → X.carrier)
    (loc : LocalSections U X q) (F : X.carrier → Y.carrier)
    (h : MDifferentiable J(U) J(Y) (F ∘ q)) : MDifferentiable J(X) J(Y) F := by
  intro x
  obtain ⟨s, hs, hr⟩ := loc.sectionAt x
  apply ((h (s x)).comp x hs).congr_of_eventuallyEq
  filter_upwards [hr] with z hz
  exact (congrArg F hz).symm

/-- Lift the vector at the source through dq, impose the Higgs equation
upstairs, and descend the equation through the chain rule. -/
def ofLift {X Y : Object S} {U : ComplexManifold.{u}} (q : U.carrier → X.total.carrier)
    (dq : MDifferentiable J(U) J(X.total) q) (loc : LocalSections U X.total q)
    (F : X.total.carrier → Y.total.carrier) (over : ∀ x, Y.projection (F x) = X.projection x)
    (hol : MDifferentiable J(U) J(Y.total) (F ∘ q))
    (upstairs : ∀ x : X.total.carrier, ∀ b : S.model, ∃ a : U.carrier, ∃ v : U.model,
      q a = x ∧ mfderiv J(U) J(X.total) q a v = X.theta x b ∧
      mfderiv J(U) J(Y.total) (F ∘ q) a v = Y.theta (F x) b) : Hom X Y where
  map := ⟨F,holomorphic_of_lift q loc F hol⟩
  over := over
  intertwines := by
    intro x b
    obtain ⟨a,v,rfl,hv,hθ⟩ := upstairs x b
    erw [mfderiv_comp_apply a (holomorphic_of_lift q loc F hol _) (dq a) v, hv] at hθ
    exact hθ

/-- Data established on a common harmonic cover for a single arrow. -/
def LocalComparison (X Y : Object S) (F : X.total.carrier → Y.total.carrier) : Prop :=
  ∃ (U : ComplexManifold.{u}) (q : U.carrier → X.total.carrier),
      MDifferentiable J(U) J(X.total) q ∧ LocalSections U X.total q ∧
      (∀ x, Y.projection (F x) = X.projection x) ∧
      MDifferentiable J(U) J(Y.total) (F ∘ q) ∧
      ∀ x : X.total.carrier, ∀ b : S.model, ∃ a : U.carrier, ∃ v : U.model,
        q a = x ∧ mfderiv J(U) J(X.total) q a v = X.theta x b ∧
        mfderiv J(U) J(Y.total) (F ∘ q) a v = Y.theta (F x) b

variable {C : Type v} [Category C]

/-- A category of presented flat objects sends its arrows to their original
maps as soon as the local harmonic comparison supplies the cover data
above. The argument permits the flat and Higgs complex structures to differ. -/
def correspondence (obj : C → Object S) (map : ∀ {A B : C}, (A ⟶ B) →
      (obj A).total.carrier → (obj B).total.carrier)
    (lift : ∀ {A B : C} (f : A ⟶ B), LocalComparison (obj A) (obj B) (map f))
    (hid : ∀ A x, map (𝟙 A) x = x)
    (hcomp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D) x, map (f ≫ g) x = map g (map f x)) :
    C ⥤ Object S where
  obj := obj
  map f :=
    let w := lift f
    let h := w.choose_spec.choose_spec
    ofLift w.choose_spec.choose h.1 h.2.1 (map f) h.2.2.1 h.2.2.2.1 h.2.2.2.2
  map_id A := Hom.ext (hid A)
  map_comp f g := Hom.ext (hcomp f g)

theorem correspondence_faithful (obj : C → Object S) (map lift hid hcomp)
    (inj : ∀ {A B : C}, Function.Injective (@map A B)) :
    (correspondence obj @map @lift hid @hcomp).Faithful where
  map_injective h := inj (funext fun x => congrArg (fun g => Hom.map g x) h)

end NonlinearHodge.PaperGeometry.HiggsMorphisms
