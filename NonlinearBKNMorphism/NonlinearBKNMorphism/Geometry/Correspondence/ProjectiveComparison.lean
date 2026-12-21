import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionReduction
import NonlinearBKNMorphism.Geometry.Correspondence.LinearOrbits

/-!
# Admissibility for projective actions on the monodromy fibers

No rational orbit coordinates need to be specified. Each group
element separately acts by a projective transformation in the indicated
embedding. The metrics are constructed from the harmonic splittings.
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

    [CompactSpace ((atlas K).Space L)]
    {I J : Type} [Fintype I] [Fintype J]
    {a : Coordinates L.Y I} {b : Coordinates M.Y J}

theorem admissible_onto (ha : LinearOrbits L a) (hb : LinearOrbits M b) :
    Function.Surjective (admissibleEmbedding L M) := by
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact (ProjectiveMonodromy.linearEquiv ha hb).surjective

namespace Splitting

variable (c : Splitting.{u,v} L) (d : Splitting.{u,w} M)
    (ha : LinearOrbits L a) (hb : LinearOrbits M b)

/-- Both bijections of Theorem 1.13 composed on the original path quotients. -/
def projective :
    Admissible.Hom L M ≃ c.reduction.HiggsMaps d.reduction c.source.h c.source.reg := by
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact (ProjectiveMonodromy.linearEquiv ha hb).trans (c.correspondence d)

theorem projective_val (f : Admissible.Hom L M) :
    (c.projective d ha hb f).val = (admissibleEmbedding L M f).val := rfl

theorem projective_symm_val
    (F : c.reduction.HiggsMaps d.reduction c.source.h c.source.reg) :
    (admissibleEmbedding L M ((c.projective d ha hb).symm F)).val = F.val := by
  have h := c.projective_val d ha hb ((c.projective d ha hb).symm F)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem projective_apply (f : Admissible.Hom L M) (p : PathCover K) (y : L.Y.carrier) :
    (c.projective d ha hb f).val.map ((atlas K).point L p y) =
      (atlas K).point M p (f.val.ψ y) :=
  c.equivariant_apply d f.val p y

theorem projective_onTotal (f : Admissible.Hom L M) (x : L.Total) :
    (c.projective d ha hb f).val.map ((atlas K).identity L x) =
      (atlas K).identity M (f.val.onTotal x) := rfl

end Splitting

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
