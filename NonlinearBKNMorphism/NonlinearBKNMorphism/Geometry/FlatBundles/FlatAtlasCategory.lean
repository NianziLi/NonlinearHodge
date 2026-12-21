import NonlinearBKNMorphism.Geometry.FlatBundles.FlatComparisonCharts

/-! # Morphisms of bundles with flat holomorphic product atlases -/

noncomputable section
open CategoryTheory Set
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.FlatCharts

universe u
variable (B : Type u) [TopologicalSpace B]

/-- A geometric bundle specified by flat holomorphic product charts. -/
structure AtlasBundle where
  fiber : ComplexManifold.{u}
  indices : Type u
  core : FiberBundleCore indices B fiber.carrier
  flat : Flat core
  hol : FiberHolomorphic fiber core

namespace AtlasBundle
variable {B} (X Y Z : AtlasBundle B)

def transport := atlasTransport X.fiber X.core X.flat X.hol

def endpoint {s t : B} (γ : Path s t) := continuedValue X.fiber X.core X.flat γ 1

theorem transport_path {s t : B} (γ : Path s t) (y : X.fiber.carrier) :
    (X.transport.map (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk t from ⟦γ⟧)).toFun y =
      X.endpoint γ y := rfl

/-- A map of total spaces over the identity, holomorphic on fibers and
commuting with horizontal lifts of actual base paths. -/
structure Hom where
  toFun : X.core.TotalSpace → Y.core.TotalSpace
  projects : ∀ z, (toFun z).1 = z.1
  holomorphic : ∀ b : B, MDifferentiable 𝓘(ℂ,X.fiber.model) 𝓘(ℂ,Y.fiber.model)
    (fun y : X.fiber.carrier => (toFun ⟨b,y⟩).2)
  horizontal : ∀ {s t : B} (γ : Path s t) (y : X.fiber.carrier),
    (toFun ⟨t,X.endpoint γ y⟩).2 = Y.endpoint γ (toFun ⟨s,y⟩).2

variable {X Y Z}

def Hom.fiberMap (f : X.Hom Y) (s : B) : X.fiber ⟶ Y.fiber :=
  ⟨fun y => (f.toFun ⟨s,y⟩).2,f.holomorphic s⟩

theorem Hom.onFiber (f : X.Hom Y) (s : B) (y : X.fiber.carrier) :
    f.toFun ⟨s,y⟩ = ⟨s,(f.fiberMap s).toFun y⟩ := by
  apply Bundle.TotalSpace.ext
  · exact f.projects _
  · exact heq_of_eq rfl

@[ext] theorem Hom.ext {f g : X.Hom Y} (h : ∀ z, f.toFun z = g.toFun z) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def identity (X : AtlasBundle B) : X.Hom X :=
  ⟨id,fun _ => rfl,fun _ => mdifferentiable_id, fun _ _ => rfl⟩

def compose (f : X.Hom Y) (g : Y.Hom Z) : X.Hom Z where
  toFun := g.toFun ∘ f.toFun
  projects z := (g.projects _).trans (f.projects z)
  holomorphic s := by
    change MDifferentiable _ _ (fun y : X.fiber.carrier => (g.toFun (f.toFun ⟨s,y⟩)).2)
    have h : (fun y : X.fiber.carrier => (g.toFun (f.toFun ⟨s,y⟩)).2) =
        (g.fiberMap s).toFun ∘ (f.fiberMap s).toFun := by
      funext y
      exact congrArg (fun z : Y.core.TotalSpace => (g.toFun z).2) (f.onFiber s y)
    rw [h]
    exact (g.holomorphic s).comp (f.holomorphic s)
  horizontal {s t} γ y := by
    change (g.toFun (f.toFun ⟨t,_⟩)).2 = Z.endpoint γ (g.toFun (f.toFun ⟨s,y⟩)).2
    rw [f.onFiber,f.onFiber]
    change (g.toFun ⟨t,(f.toFun ⟨t,X.endpoint γ y⟩).2⟩).2 = _
    rw [f.horizontal]
    exact g.horizontal γ ((f.fiberMap s).toFun y)

instance : Category (AtlasBundle B) where
  Hom := Hom
  id := identity
  comp := compose
  id_comp _ := Hom.ext (fun _ => rfl)
  comp_id _ := Hom.ext (fun _ => rfl)
  assoc _ _ _ := Hom.ext (fun _ => rfl)

/-- Monodromy of flat holomorphic charts, functorial for maps of the
underlying total spaces. -/
def monodromyFunctor : AtlasBundle B ⥤ (FundamentalGroupoid B ⥤ ComplexManifold.{u}) where
  obj X := X.transport
  map f := {
    app := fun s => f.fiberMap s.as
    naturality := by
      intro s t a
      induction a using Quotient.inductionOn with
      | h γ => exact ComplexManifold.HolomorphicMap.ext (f.horizontal γ) }
  map_id X := by ext; rfl
  map_comp f g := by
    apply NatTrans.ext
    funext s
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    exact congrArg (fun z : _ => (g.toFun z).2) (f.onFiber s.as y)

/-- A natural transformation assembles into a unique map of the original
total spaces. Its fiber components are holomorphic and it commutes with
horizontal lifts since these are precisely the atlas transports. -/
def fullyFaithfulMonodromy : (monodromyFunctor (B := B)).FullyFaithful where
  preimage {X Y} f := {
    toFun z := ⟨z.1,(f.app (.mk z.1)).toFun z.2⟩
    projects _ := rfl
    holomorphic s := (f.app (.mk s)).holomorphic
    horizontal {s t} γ y :=
      congrArg (fun h : X.fiber ⟶ Y.fiber => h.toFun y)
        (f.naturality (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk t from ⟦γ⟧)) }
  map_preimage f := by ext; rfl
  preimage_map f := Hom.ext (fun z => (f.onFiber z.1 z.2).symm)

end AtlasBundle
end NonlinearHodge.PaperGeometry.FlatCharts
