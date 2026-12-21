import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionHodge
import NonlinearBKNMorphism.Geometry.Correspondence.FiberDimension

/-!
# The comparison theorem on compact path suspensions

A smooth Kähler form for the induced complex structure suffices. The
total space of the source is assumed compact, and no dimension or
semi-Kähler condition is supplied separately. The projective conclusion
uses rationality on a chart of each orbit.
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

variable {K : KahlerBase.{u}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]
    (c : Reduction.{u,v} L) (d : Reduction.{u,w} M)
    (h : (x : (atlas K).Space L) → Hermitian _ ((inducedJ (monodromyBundle L) c.H).J x))
    (reg : SourcePower.Regular c.H h)
    (closed : Subfibrations.ClosedTwo (SourcePower.fundamental c.H h))

variable [CompactSpace ((atlas K).Space L)]

/-- Theorem 1.13 on the two given harmonic reductions. -/
def Reduction.correspondence : FlatMaps L M ≃ c.HiggsMaps d h reg := by
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact c.degreeEquiv d h reg
    (closedPowerOn_of_closed ((SourcePower.regular_iff_smooth c.H h).mp reg) closed _)

theorem Reduction.correspondence_apply (F : FlatMaps L M) :
    (c.correspondence d h reg closed F).val = F.val := rfl

theorem Reduction.correspondence_symm_apply (F : c.HiggsMaps d h reg) :
    ((c.correspondence d h reg closed).symm F).val = F.val := rfl

theorem Reduction.correspondence_transport (f : FlatMorphism L M)
    (p : PathCover K) (y : L.Y.carrier) :
    (c.correspondence d h reg closed (flatEquiv L M f)).val.map ((atlas K).point L p y) =
      (atlas K).point M p (f.ψ y) :=
  flatEquiv_apply L M f p y

/-- Characterization on the original smooth maps. The admissible maps
are included by descent and exhaust the flat maps in the projective case. -/
theorem Reduction.comparison :
    (∀ F : FlatMaps L M, (c.correspondence d h reg closed F).val = F.val) ∧
    (∀ F : c.HiggsMaps d h reg, ((c.correspondence d h reg closed).symm F).val = F.val) ∧
    Function.Injective (admissibleEmbedding L M) ∧
    (∀ {I J : Type} [Fintype I] [Fintype J] (a : Coordinates L.Y I) (b : Coordinates M.Y J),
      RationalOrbits (L := L) a → RationalOrbits (L := M) b →
      Function.Surjective (admissibleEmbedding L M)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, (admissibleEmbedding L M).injective, ?_⟩
  intro I J _ _ a b ha hb
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact (rationalFlatEquiv a b ha hb).surjective

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
