import NonlinearBKNMorphism.Geometry.Suspension.FundamentalTransport
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Complex.Basic

/-! # Holomorphic fibers and their representations -/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry

universe u

/-- A complex manifold with its complex model space. Keeping the model in
the object permits the fiber to vary in the monodromy category. -/
structure ComplexManifold where
  carrier : Type u
  model : Type u
  [normModel : NormedAddCommGroup model]
  [complexModel : NormedSpace ℂ model]
  [finiteModel : FiniteDimensional ℂ model]
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace model carrier]
  [smoothAtlas : IsManifold 𝓘(ℂ, model) ⊤ carrier]
  [hausdorff : T2Space carrier]
  [countableBasis : SecondCountableTopology carrier]

attribute [instance] ComplexManifold.normModel ComplexManifold.complexModel
  ComplexManifold.finiteModel ComplexManifold.topology ComplexManifold.charted
  ComplexManifold.smoothAtlas ComplexManifold.hausdorff ComplexManifold.countableBasis

namespace ComplexManifold

/-- Holomorphic maps of complex manifolds, in the usual differentiability
formulation. -/
structure HolomorphicMap (X Y : ComplexManifold.{u}) where
  toFun : X.carrier → Y.carrier
  holomorphic : MDifferentiable 𝓘(ℂ, X.model) 𝓘(ℂ, Y.model) toFun

instance (X Y : ComplexManifold.{u}) :
    CoeFun (HolomorphicMap X Y) (fun _ => X.carrier → Y.carrier) := ⟨HolomorphicMap.toFun⟩

@[ext] theorem HolomorphicMap.ext {X Y : ComplexManifold.{u}} {f g : HolomorphicMap X Y}
    (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

instance : Category.{u} ComplexManifold.{u} where
  Hom := HolomorphicMap
  id _ := ⟨id, mdifferentiable_id⟩
  comp f g := ⟨g ∘ f, g.holomorphic.comp f.holomorphic⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The automorphisms of a complex manifold are precisely holomorphic maps
with a holomorphic inverse. -/
def automorphismOfInverse {X : ComplexManifold.{u}} (f g : X ⟶ X)
    (left : ∀ x, HolomorphicMap.toFun g (HolomorphicMap.toFun f x) = x)
    (right : ∀ x, HolomorphicMap.toFun f (HolomorphicMap.toFun g x) = x) : Aut X :=
  ⟨f, g, HolomorphicMap.ext left, HolomorphicMap.ext right⟩

/-- The representation category appearing in Theorem 3.19. The structure
maps of a group action in this category are biholomorphisms. -/
abbrev Representations (Γ : Type u) [Group Γ] := Action ComplexManifold.{u} Γ

/-- Theorem 3.19 after identifying flat bundles with their holomorphic
parallel-transport functors. -/
def monodromy {S : Type u} [TopologicalSpace S] [PathConnectedSpace S] (s : S) :
    (FundamentalGroupoid S ⥤ ComplexManifold.{u}) ≌ Representations (FundamentalGroup S s) :=
  FundamentalTransport.monodromy s

end ComplexManifold
end NonlinearHodge.PaperGeometry
