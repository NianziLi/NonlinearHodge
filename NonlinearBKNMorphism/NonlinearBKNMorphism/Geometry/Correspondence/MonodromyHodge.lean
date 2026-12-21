import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyExistence
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothHodgeMaps

/-!
# Theorem 1.13 for the original reductive representations

All reductions and their harmonic equations come from the monodromy.
The prescribed smooth Kähler metric of the source enters only the
degree. On compact projective fibers the same comparison also uses
the original admissible morphism category.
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
set_option maxHeartbeats 2400000
open ProjectiveMonodromy

namespace MatrixMetric
variable {K : KahlerBase.{0}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]
    [Nonempty M.Y.carrier]
    {m : MatrixMetric L} {n : MatrixMetric M}
    (a : m.HasAction) (b : n.HasAction)

abbrev HasAction.endpoint (a : m.HasAction) := (m.harmonicSplitting a).reduction

variable (h : (x : (atlas K).Space L) →
      Hermitian _ ((inducedJ (monodromyBundle L) a.endpoint.H).J x))
    (reg : SourcePower.Regular a.endpoint.H h)
    (closed : Subfibrations.ClosedTwo (SourcePower.fundamental a.endpoint.H h))
    [CompactSpace ((atlas K).Space L)]

/-- The underlying map is unchanged in both directions. -/
def correspondence : FlatMaps L M ≃ a.endpoint.HiggsMaps b.endpoint h reg :=
  a.endpoint.correspondence b.endpoint h reg closed

theorem correspondence_val (F : FlatMaps L M) :
    (correspondence a b h reg closed F).val = F.val := rfl

theorem correspondence_symm_val (F : a.endpoint.HiggsMaps b.endpoint h reg) :
    ((correspondence a b h reg closed).symm F).val = F.val := rfl

theorem correspondence_total (F : FlatMorphism L M) (x : L.Total) :
    (correspondence a b h reg closed (flatEquiv L M F)).val.map
      ((atlas K).identity L x) = (atlas K).identity M (F.onTotal x) := rfl

/-- A Kähler metric for the source can also be obtained from the same
monodromy data by the coupling construction. -/
def canonical :
    FlatMaps L M ≃ a.endpoint.HiggsMaps b.endpoint
      (m.harmonicSplitting a).source.h (m.harmonicSplitting a).source.reg :=
  (m.harmonicSplitting a).correspondence (n.harmonicSplitting b)

variable {I J : Type} [Fintype I] [Fintype J] [CompactSpace M.Y.carrier]
    (c : Coordinates L.Y I) (d : Coordinates M.Y J)

def projective_correspondence : Admissible.Hom L M ≃ a.endpoint.HiggsMaps b.endpoint h reg := by
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact (all_flat_maps a b c d).trans (correspondence a b h reg closed)

theorem projective_correspondence_total (F : Admissible.Hom L M) (x : L.Total) :
    (projective_correspondence a b h reg closed c d F).val.map
      ((atlas K).identity L x) = (atlas K).identity M (F.val.onTotal x) := rfl

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
