import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionHarmonic
import NonlinearBKNMorphism.Geometry.Correspondence.PathAxes
import NonlinearBKNMorphism.Geometry.Correspondence.PathFiberMetric
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionReduction

/-!
# The splitting on the path quotient from a reduced connection

The real field is recovered from the displacement of two horizontal
lifts. All chart domains, vertical generators, the fields of both
types, and the flat part of the equations are constructed.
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

universe u v w
attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel chartsModule chartsTower
set_option maxHeartbeats 1200000
open ProjectiveMonodromy
open Coupling.Global GeometricData

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    [Nonempty L.Y.carrier]

local notation "Q₀" => monodromyBundle L
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "B" => K.S.model

open ConnectionFields

section Construction

/-- Assumptions are expressed in terms of the reduced connection H.
There are no Higgs fields or chosen coordinates among the inputs. -/
def splittingOfConnection
    (H : Sections.RealConnection K.S.model L.Y.model (monodromyBundle L).f)
    (g : FiberwiseKahlerMetric (monodromyBundle L))
    (m : FiberComoment K.S.model L.Y.model (monodromyBundle L).f)
    (hh : ∀ x, (Axes.family L x).RelativeHol (lifts (P := Q₀) H ((Q₀).f x)))
    (ha : RotatedDomain Q₀ H (realConnection L) m)
    (hp : m.Parallel H) (he : GeometricData.Equivariant (P := Q₀) g m)
    (hl : Hamiltonian.RelativeLaw (P := Q₀) g m)
    (hw : Hamiltonian.PreservesFiberForm (P := Q₀) g H)
    (hd : ∀ x, (Axes.coordinates L H x).FlatEquations) :
    Splitting.{u,u} L where
  model := L.Y.model
  domain := Axes.domain L
  index _ := L.Y.carrier
  H := H
  g := g
  θ := theta Q₀ H (realConnection L)
  θbar := thetaBar Q₀ H (realConnection L)
  moment := m
  axes x := (Axes.coordinates L H x).axesOfConnections (Axes.flat L H x) (hh x) ha
  parallel := hp
  equivariant := he
  vertical := hl
  preserves := hw
  harmonic x := ((Axes.coordinates L H x).harmonic_iff_flat (Axes.flat L H x)
    (recover Q₀ H (realConnection L))).mpr (hd x)
  split := recover Q₀ H (realConnection L)

end Construction

namespace ReductionData

open Associated

attribute [local instance] structureAction tensorAction

@[instance_reducible] private def quotientAction' {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance {L : ReductiveOfKahlerType K} {form : SuspendedMetric.Tensor L.Y} :
    MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) := quotientAction' _

variable {L} {form : SuspendedMetric.Tensor L.Y}
    {U : PathCover K → L.G.Points ⧸ stabilizer L form}
    {equiv : ∀ γ : K.PiOne, ∀ p : PathCover K, U (γ • p) = L.ρ γ • U p}
    {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form U equiv (Z := Z))
    (h : SuspendedMetric.Kahler L.Y form) (c : Chart.Cover R.associated)

local notation "H₀" => R.connection h c
local notation "g₀" => R.metric h c

/-- The metric and preservation identity are those of the compact
reduction, and the total connection is the original monodromy one. -/
def splitting
    (m : FiberComoment K.S.model L.Y.model (monodromyBundle L).f)
    (hh : ∀ x, (Axes.family L x).RelativeHol (lifts (P := Q₀) H₀ ((Q₀).f x)))
    (ha : RotatedDomain Q₀ H₀ (realConnection L) m)
    (hp : m.Parallel H₀) (he : GeometricData.Equivariant (P := Q₀) g₀ m)
    (hl : Hamiltonian.RelativeLaw (P := Q₀) g₀ m)
    (hd : ∀ x, (Axes.coordinates L H₀ x).FlatEquations) : Splitting.{u,u} L :=
  splittingOfConnection L H₀ g₀ m hh ha hp he hl (R.closed_inducing h c).2.2.2 hd

end ReductionData

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
