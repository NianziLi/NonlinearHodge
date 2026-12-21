import Mathlib.CategoryTheory.Whiskering
import NonlinearBKNMorphism.Geometry.Correspondence.RealizedEndpoint

/-!
# The compact functor and independence of choices

Objects of the source category remember just the flat data. The extra
choices are made separately at each object. Any two choices produce
naturally isomorphic functors, by maps that induce the identity on the
underlying path quotients.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel chartsModule chartsTower
set_option maxHeartbeats 1200000
open ProjectiveMonodromy
open Coupling.Global GeometricData
open ComplexCoordinates CategoryTheory

structure CompactObject (K : KahlerBase.{0}) where
  base : ReductiveOfKahlerType K
  [nonempty : Nonempty base.Y.carrier]
  [compact : CompactSpace base.Y.carrier]

attribute [instance] CompactObject.nonempty CompactObject.compact

namespace CompactObject
variable {K : KahlerBase.{0}}

instance : Category.{0} (CompactObject K) where
  Hom X Y := X.base ⟶ Y.base
  id X := 𝟙 X.base
  comp f g := f ≫ g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Harmonic splitting together with smooth coordinates for the
complex structure induced by its real connection. -/
structure Solution (X : CompactObject K) where
  data : Splitting.{0,0} X.base
  E : Type
  [norm : NormedAddCommGroup E]
  [complex : NormedSpace ℂ E]
  [finite : FiniteDimensional ℂ E]
  atlas : Cover (inducedJ (monodromyBundle X.base) data.H).endomorphism E
  smooth : atlas.Smooth

attribute [instance] Solution.norm Solution.complex Solution.finite

def Solution.endpoint {X : CompactObject K} (a : Solution X) : Endpoint K :=
  a.data.endpoint a.atlas a.smooth

variable (R T : ∀ X : CompactObject K, Solution X)

def choose : CompactObject K ⥤ Endpoint K where
  obj X := (R X).endpoint
  map f := f

instance choose_faithful : (choose R).Faithful where
  map_injective := fun h => h

def functor : CompactObject K ⥤ HiggsMorphisms.Object K.S :=
  choose R ⋙ Endpoint.functor K

instance faithful : (functor R).Faithful := by unfold functor; infer_instance

/-- On every quotient point the chosen functor uses the original map. -/
theorem onTotal {X Y : CompactObject K} (f : X ⟶ Y) (t : X.base.Total) :
    (HiggsMorphisms.Hom.map ((functor R).map f)) ((R X).endpoint.realize t) =
      (R Y).endpoint.realize (f.val.onTotal t) :=
  Endpoint.onTotal (X := (R X).endpoint) (Y := (R Y).endpoint) f t

def compareSolutions : choose R ≅ choose T where
  hom := { app := fun X => 𝟙 X.base, naturality := fun _ _ _ => rfl }
  inv := { app := fun X => 𝟙 X.base, naturality := fun _ _ _ => rfl }
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

def canonical : functor R ≅ functor T :=
  Functor.isoWhiskerRight (compareSolutions R T) (Endpoint.functor K)

theorem canonical_apply (X : CompactObject K) (t : X.base.Total) :
    (HiggsMorphisms.Hom.map ((canonical R T).hom.app X)) ((R X).endpoint.realize t) =
      (T X).endpoint.realize t := by
  have ht : (show Admissible.Hom X.base X.base from 𝟙 X.base).val.onTotal t = t := Quot.inductionOn t fun _ => rfl
  exact (Endpoint.onTotal (X := (R X).endpoint) (Y := (T X).endpoint) (𝟙 X.base) t).trans
    (congrArg (T X).endpoint.realize ht)

theorem exists_faithful (h : ∀ X : CompactObject K, Nonempty (Solution X)) :
    ∃ F : CompactObject K ⥤ HiggsMorphisms.Object K.S, F.Faithful :=
  ⟨functor (fun X => Classical.choice (h X)),inferInstance⟩

end CompactObject
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
