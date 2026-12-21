import NonlinearBKNMorphism.Geometry.Correspondence.CurvatureComoment
import NonlinearBKNMorphism.Geometry.Correspondence.UnifiedCharts

/-!
# Projectable Hamiltonian fields for the section identities

The connection can be curved and neither Higgs operator needs to
be integrable. Only the domain of the horizontal bracket enters.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}

open Bochner GeometricData MeasureTheory

local instance sectionActRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance sectionActReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S


structure SectionAction (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  L : X → Type (max u j)
  E : X → Type u
  index : X → Type j
  [ring : ∀ x, LieRing (L x)]
  [algebra : ∀ x, LieAlgebra ℂ (L x)]
  [realModule : ∀ x, Module ℝ (L x)]
  [tower : ∀ x, IsScalarTower ℝ ℂ (L x)]
  [group : ∀ x, AddCommGroup (E x)]
  [complexModule : ∀ x, Module ℂ (E x)]
  presentation : (x : X) → Presentation g H θ θbar x F (L x) (E x) (index x)
  action : CurvatureAction presentation m
  conjugate : SmoothConjugateField P θbar

namespace SectionAction

attribute [instance] SectionAction.ring SectionAction.algebra SectionAction.realModule
  SectionAction.tower SectionAction.group SectionAction.complexModule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower

variable {m : FiberComoment B V P.f}

def of_geometric [Nontrivial F]
    (q : (x : X) → GeometricData g H θ θbar m x (U x) (ι x)) :
    SectionAction.{u,v,w,z,j} g H θ θbar m F where
  L x := fields (U x) (ι x)
  E x := functions (U x)
  index := ι
  presentation x := (q x).data.presentation
  action := GeometricData.action q
  conjugate := GeometricData.smooth_conjugate q

def of_discrete [Subsingleton F] (g : FiberwiseKahlerMetric P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x))
    (m : FiberComoment B V P.f) :
    SectionAction.{u,v,w,z,j} g H θ θbar m F where
  L _ := DiscreteFiber.Symbols.{u,j} B
  E _ := F
  index _ := PUnit.{j+1}
  presentation := DiscreteFiber.family g θ θbar q
  action := DiscreteFiber.action g θ θbar q m
  conjugate := DiscreteFiber.smooth q θbar

def of_axes (q : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
    (hp : m.Parallel H) (he : Equivariant g m) (hd : CurvatureInDomain H m) :
    SectionAction.{u,v,w,z,j} g H θ θbar m F := by
  classical
  by_cases hf : Nontrivial F
  · exact of_geometric (fun x =>
      (q x).coordinates.from_comoment hp he (q x).horizontal (q x).vertical
        (q x).adapted (hd (P.f x)))
  · let _ := not_nontrivial_iff_subsingleton.mp hf
    exact of_discrete g θ θbar (fun x => (q x).coordinates) m

end SectionAction
end NonlinearBKNMorphism.Graphs.Hamiltonian
