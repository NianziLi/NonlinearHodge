import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionCriterion
import NonlinearBKNMorphism.Geometry.Correspondence.NaturalTensors
import NonlinearBKNMorphism.Geometry.Correspondence.UnifiedSourceMetric
import NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler

/-!
# The comparison from harmonic splittings of the monodromy connections

The local hypotheses concern the original connection and generators
on the path quotient. The curvatures of these operators determine
the coupling forms. The Kähler tensor on the base then supplies
a metric on the compact source by adding a multiple of its pullback.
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

local notation "P" => monodromyBundle L
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "B" => K.S.model

/-- A harmonic splitting, with the equations written using the
vertical components of the original operators. -/
structure Splitting where
  model : Type u
  [norm : NormedAddCommGroup model]
  [complex : NormedSpace ℂ model]
  [finite : FiniteDimensional ℂ model]
  domain : X → TopologicalSpace.Opens (B × model)
  index : X → Type v
  H : RealConnection B L.Y.model (P).f
  g : FiberwiseKahlerMetric P
  θ : AlmostHiggsField P
  θbar : (x : X) → antiSpace B →ₗ[ℂ] (P).T10 x
  moment : FiberComoment B L.Y.model (P).f
  axes : (x : X) → HolomorphicAxes H θ θbar moment x (domain x) (index x)
  parallel : moment.Parallel H
  equivariant : Equivariant g moment
  vertical : RelativeLaw g moment
  preserves : PreservesFiberForm g H
  harmonic : ∀ x, (axes x).coordinates.Harmonic θ θbar
  split : ∀ x b, H.lift x b + realShift P θ θbar x b = (realConnection L).lift x b

attribute [instance] Splitting.norm Splitting.complex Splitting.finite

variable {L} {M : ReductiveOfKahlerType K} [Nonempty M.Y.carrier]
    (c : Splitting.{u,v} L) (d : Splitting.{u,w} M)

namespace Splitting

def charts : UnifiedCharts.{u,u,u,u,v} c.g c.H c.θ c.θbar c.model :=
  UnifiedCharts.of_operators c.axes c.parallel c.equivariant c.vertical c.preserves c.harmonic

private theorem eq_conn {H G : RealConnection B L.Y.model (P).f}
    (h : ∀ x b, H.lift x b = G.lift x b) : H = G := by
  have e : H.lift = G.lift := funext fun x => LinearMap.ext (h x)
  cases H
  cases G
  cases e
  rfl

def reduction : Reduction L where
  model := c.model
  H := c.H
  g := c.g
  θ := c.θ
  θbar := c.θbar
  charts := c.charts
  total := by
    apply eq_conn (L := L)
    exact c.split

variable [CompactSpace ((atlas K).Space L)]

/-- A metric obtained from the given Kähler base and coupling form. -/
def source : Thurston.Metric c.H :=
  let η := K.exists_closedHermitian
  UnifiedCharts.sourceMetricOfOperators c.axes c.parallel c.equivariant c.vertical
    c.preserves c.harmonic η.choose_spec.1 η.choose_spec.2

/-- Theorem 1.13 for the two splittings. The target consists of Higgs
maps of degree zero computed with the constructed source metric. -/
def correspondence :
    FlatMaps L M ≃ c.reduction.HiggsMaps d.reduction c.source.h c.source.reg :=
  c.reduction.correspondence d.reduction c.source.h c.source.reg c.source.closed

theorem correspondence_val (f : FlatMaps L M) :
    (c.correspondence d f).val = f.val := rfl

theorem correspondence_symm_val
    (f : c.reduction.HiggsMaps d.reduction c.source.h c.source.reg) :
    ((c.correspondence d).symm f).val = f.val := rfl

theorem equivariant_apply (f : FlatMorphism L M) (p : PathCover K) (y : L.Y.carrier) :
    (c.correspondence d (flatEquiv L M f)).val.map ((atlas K).point L p y) =
      (atlas K).point M p (f.ψ y) :=
  flatEquiv_apply L M f p y

/-- The inclusion on the left is onto in the projective situation
with a rational chart on each orbit. -/
theorem comparison :
    (∀ F : FlatMaps L M, (c.correspondence d F).val = F.val) ∧
    (∀ F : c.reduction.HiggsMaps d.reduction c.source.h c.source.reg,
      ((c.correspondence d).symm F).val = F.val) ∧
    Function.Injective (admissibleEmbedding L M) ∧
    (∀ {I J : Type} [Fintype I] [Fintype J] (a : Coordinates L.Y I) (b : Coordinates M.Y J),
      RationalOrbits (L := L) a → RationalOrbits (L := M) b →
      Function.Surjective (admissibleEmbedding L M)) :=
  c.reduction.comparison d.reduction c.source.h c.source.reg c.source.closed

end Splitting

end NonlinearBKNMorphism.Graphs.Suspension.PathCover