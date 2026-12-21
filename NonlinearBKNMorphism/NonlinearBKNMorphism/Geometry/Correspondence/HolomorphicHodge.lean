import NonlinearBKNMorphism.Geometry.Correspondence.MatchedHodge

/-!
# Theorem 1.13 for holomorphic Higgs morphisms

The source Kähler form is arbitrary. The maps of the quotient spaces
are literally the maps of the flat suspensions under the given
identifications. The target need not be compact.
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

open ComplexFiberBundle.Geometry.HarmonicMetrics

namespace MatrixMetric.Matched

variable {K : KahlerBase.{0}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]
    [Nonempty M.Y.carrier]
    {m : MatrixMetric L} {n : MatrixMetric M}
    {ωS : HiggsGerms.Form K.S} (X : Matched m ωS) (Y : Matched n ωS)
    (A : HiggsGerms.Sheets K)

variable (h : (x : Domain L) →
      Hermitian _ ((inducedJ (monodromyBundle L) X.splitting.reduction.H).J x))
    (reg : SourcePower.Regular X.splitting.reduction.H h)
    (closed : Subfibrations.ClosedTwo (SourcePower.fundamental X.splitting.reduction.H h))

abbrev HolomorphicZero :=
  {F : HiggsMorphisms.Hom (X.object A) (Y.object A) //
    (X.realization A).DegreeZero (Y.realization A) h reg (X.smooth A) (Y.smooth A) F}

variable [CompactSpace ((atlas K).Space L)]

/-- Flat morphisms correspond to holomorphic Higgs morphisms of zero degree. -/
def correspondence : FlatMaps L M ≃ X.HolomorphicZero Y A h reg :=
  (X.splitting.reduction.correspondence Y.splitting.reduction h reg closed).trans
    ((X.realization A).holomorphicEquiv (Y.realization A) h reg (X.smooth A) (Y.smooth A))

theorem correspondence_apply (F : FlatMaps L M) (x : Domain L) :
    (X.correspondence Y A h reg closed F).val.map ((X.realization A).e x) =
      (Y.realization A).e (F.val.map x) :=
  (X.realization A).holomorphicEquiv_apply (Y.realization A) h reg (X.smooth A)
    (Y.smooth A) (X.splitting.reduction.correspondence Y.splitting.reduction h reg closed F) x

theorem correspondence_symm_apply (F : X.HolomorphicZero Y A h reg) (x : Domain L) :
    F.val.map ((X.realization A).e x) =
      (Y.realization A).e (((X.correspondence Y A h reg closed).symm F).val.map x) :=
  (X.realization A).holomorphicEquiv_symm_apply (Y.realization A) h reg
    (X.smooth A) (Y.smooth A) F x

theorem correspondence_total (F : FlatMorphism L M) (t : L.Total) :
    (X.correspondence Y A h reg closed (flatEquiv L M F)).val.map (X.identify A t) =
      Y.identify A (F.onTotal t) :=
  X.correspondence_apply Y A h reg closed (flatEquiv L M F) ((atlas K).identity L t)

/-- In particular the map on admissible arrows is the original map on paths. -/
theorem admissible_total (F : Admissible.Hom L M) (t : L.Total) :
    (X.correspondence Y A h reg closed (admissibleEmbedding L M F)).val.map
      (X.identify A t) = Y.identify A (F.val.onTotal t) :=
  X.correspondence_total Y A h reg closed F.val t

/-- A source metric can also be constructed from the same harmonic splitting. -/
def canonical : FlatMaps L M ≃ X.HolomorphicZero Y A X.splitting.source.h X.splitting.source.reg :=
  (X.splitting.correspondence Y.splitting).trans
    ((X.realization A).holomorphicEquiv (Y.realization A) _ _ (X.smooth A) (Y.smooth A))

variable {I J : Type} [Fintype I] [Fintype J] [CompactSpace M.Y.carrier]
    (c : Coordinates L.Y I) (d : Coordinates M.Y J)

def projective : Admissible.Hom L M ≃ X.HolomorphicZero Y A h reg := by
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact (all_flat_maps X.r.hasAction Y.r.hasAction c d).trans
    (X.correspondence Y A h reg closed)

theorem projective_total (F : Admissible.Hom L M) (t : L.Total) :
    (X.projective Y A h reg closed c d F).val.map (X.identify A t) =
      Y.identify A (F.val.onTotal t) :=
  X.admissible_total Y A h reg closed F t

end MatrixMetric.Matched
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
