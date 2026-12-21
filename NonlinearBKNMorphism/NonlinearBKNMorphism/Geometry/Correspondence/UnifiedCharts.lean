import NonlinearBKNMorphism.Geometry.Correspondence.FiberAdapted
import NonlinearBKNMorphism.Geometry.Correspondence.DiscreteLaw
import NonlinearBKNMorphism.Geometry.Correspondence.DiscreteAction
import NonlinearBKNMorphism.Geometry.Correspondence.CouplingClosed

/-!
# Harmonic chart constructions in every fiber dimension

The algebra, the test functions and the chart indices may vary over
the total space. Either construction supplies the same presentation
laws, with the given comoment and the original real connection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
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

open Bochner GeometricData

structure UnifiedCharts (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  moment : FiberComoment B V P.f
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
  flat : ∀ x, (presentation x).Flat
  higgs : ∀ x, (presentation x).Higgs
  action : CurvatureAction presentation moment
  conjugate : SmoothConjugateField P θbar
  vertical : RelativeLaw g moment
  parallel : moment.Parallel H
  preserves : PreservesFiberForm g H

namespace UnifiedCharts

attribute [instance] UnifiedCharts.ring UnifiedCharts.algebra UnifiedCharts.realModule
  UnifiedCharts.tower UnifiedCharts.group UnifiedCharts.complexModule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower

def positive [Nontrivial F] (q : HarmonicCharts g H θ θbar U ι) :
    UnifiedCharts.{u,v,w,z,j} g H θ θbar F where
  moment := q.moment
  L x := fields (U x) (ι x)
  E x := functions (U x)
  index := ι
  presentation := q.presentation
  flat := q.flat
  higgs := q.higgs
  action := q.action
  conjugate := q.conjugate
  vertical := q.vertical
  parallel := q.parallel
  preserves := q.preserves

def discrete [Subsingleton F] (g : FiberwiseKahlerMetric P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x))
    (m : FiberComoment B V P.f) :
    UnifiedCharts.{u,v,w,z,j} g H θ θbar F where
  moment := m
  L _ := DiscreteFiber.Symbols.{u,j} B
  E _ := F
  index _ := PUnit.{j+1}
  presentation := DiscreteFiber.family g θ θbar q
  flat x := DiscreteFiber.flat (q x)
  higgs x := DiscreteFiber.higgs (q x)
  action := DiscreteFiber.action g θ θbar q m
  conjugate := DiscreteFiber.smooth q θbar
  vertical := DiscreteFiber.relativeLaw q m g
  parallel := DiscreteFiber.parallel q m
  preserves := DiscreteFiber.preserves q g

def zeroMoment (P : ComplexFiberBundleOver B V X S Y) : FiberComoment B V P.f where
  space _ := ⊥
  vertical _ Y hY x := by
    have h : Y = 0 := hY
    rw [h,Pi.zero_apply,map_zero]
  μ _ := 0

/-- In dimension zero no additional hypotheses on either field are needed. -/
def of_discrete [Subsingleton F] (g : FiberwiseKahlerMetric P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)) :
    UnifiedCharts.{u,v,w,z,j} g H θ θbar F :=
  discrete g θ θbar q (zeroMoment P)

/-- A single construction for arbitrary relative dimension. -/
def of_operators {m : FiberComoment B V P.f}
    (q : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
    (hp : m.Parallel H) (he : Equivariant g m)
    (hl : RelativeLaw g m) (hs : PreservesFiberForm g H)
    (h : ∀ x, (q x).coordinates.Harmonic θ θbar) :
    UnifiedCharts.{u,v,w,z,j} g H θ θbar F := by
  classical
  by_cases hf : Nontrivial F
  · exact positive (HarmonicCharts.of_operators q hp he hl hs h)
  · let _ := not_nontrivial_iff_subsingleton.mp hf
    exact discrete g θ θbar (fun x => (q x).coordinates) m

def of_fiberAdapted {m : FiberComoment B V P.f}
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x))
    (hH : ∀ x, (q x).charts.RelativeHol (lifts (P := P) H (P.f x)))
    (hR : ∀ x, (q x).charts.RelativeHol (generators θ θbar (P.f x)))
    (hp : m.Parallel H) (he : Equivariant g m)
    (hl : RelativeLaw g m) (hw : PreservesFiberForm g H)
    (h : ∀ x, (q x).Harmonic θ θbar)
    (hs : SmoothConjugateField P θbar) (ha : FiberAdapted θ θbar m) :
    UnifiedCharts.{u,v,w,z,j} g H θ θbar F :=
  of_operators (fun x => ⟨q x,hH x,hR x,(fiberAdapted_iff.mp ha).admissible H hs _⟩) hp he hl hw h

variable (q : UnifiedCharts.{u,v,w,z,j} g H θ θbar F) [FiniteDimensional ℝ B]

def coupling : Subfibrations.TwoForm (B × V) X := auxiliaryTwo q.presentation

omit [FiniteDimensional ℂ F]

theorem induces : Induces g H (fun x => bilinear (Global.val q.coupling x)) :=
  auxiliary_induces q.presentation

theorem corrected : Corrected q.presentation q.coupling 0 :=
  auxiliary_corrected q.presentation

theorem smooth : Subfibrations.SmoothTwo q.coupling :=
  q.action.auxiliary_smooth q.vertical

theorem closed : Subfibrations.ClosedTwo q.coupling :=
  q.action.auxiliary_closed q.preserves q.vertical q.parallel

theorem law : q.moment.HamiltonianLaw q.coupling :=
  (relativeLaw_iff q.induces).mp q.vertical

end UnifiedCharts

end NonlinearBKNMorphism.Graphs.Hamiltonian
