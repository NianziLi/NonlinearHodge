import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveHamiltonian

/-!
# Morphisms for harmonic equivariant reductions

A smooth reduction with Hamiltonian model action and harmonic equations
determines its suspension data. The flat comparison only requires the
source suspension to be compact. In the projective case every flat map
is admissible, for arbitrary projective embeddings.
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

namespace MatrixMetric.SmoothReduction

variable {K : KahlerBase.{u}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]
    [Nonempty M.Y.carrier]
    {m : MatrixMetric L} {n : MatrixMetric M}
    (r : m.SmoothReduction) (s : n.SmoothReduction)
    (hr : r.Harmonic) (hs : s.Harmonic)
    [CompactSpace ((atlas K).Space L)]

abbrev ZeroDegree :=
  (r.splitting hr).reduction.HiggsMaps (s.splitting hs).reduction
    (r.splitting hr).source.h (r.splitting hr).source.reg

/-- The flat and degree-zero Higgs conditions describe the same maps. -/
def flat : FlatMaps L M ≃ r.ZeroDegree s hr hs :=
  (r.splitting hr).correspondence (s.splitting hs)

theorem flat_val (F : FlatMaps L M) : (r.flat s hr hs F).val = F.val := rfl

theorem flat_symm_val (F : r.ZeroDegree s hr hs) :
    ((r.flat s hr hs).symm F).val = F.val := rfl

theorem flat_apply (F : FlatMorphism L M) (p : PathCover K) (y : L.Y.carrier) :
    (r.flat s hr hs (flatEquiv L M F)).val.map ((atlas K).point L p y) =
      (atlas K).point M p (F.ψ y) :=
  (r.splitting hr).equivariant_apply (s.splitting hs) F p y

variable {I J : Type} [Fintype I] [Fintype J] [CompactSpace M.Y.carrier]
    (a : Coordinates L.Y I) (b : Coordinates M.Y J)

def projective : Admissible.Hom L M ≃ r.ZeroDegree s hr hs := by
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact (all_flat_maps r.hasAction s.hasAction a b).trans (r.flat s hr hs)

theorem projective_val (F : Admissible.Hom L M) :
    (r.projective s hr hs a b F).val = (admissibleEmbedding L M F).val := rfl

theorem projective_symm_val (F : r.ZeroDegree s hr hs) :
    (admissibleEmbedding L M ((r.projective s hr hs a b).symm F)).val = F.val := by
  have h := r.projective_val s hr hs a b ((r.projective s hr hs a b).symm F)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem projective_apply (F : Admissible.Hom L M) (p : PathCover K) (y : L.Y.carrier) :
    (r.projective s hr hs a b F).val.map ((atlas K).point L p y) =
      (atlas K).point M p (F.val.ψ y) :=
  r.flat_apply s hr hs F.val p y

theorem projective_onTotal (F : Admissible.Hom L M) (x : L.Total) :
    (r.projective s hr hs a b F).val.map ((atlas K).identity L x) =
      (atlas K).identity M (F.val.onTotal x) := rfl

end MatrixMetric.SmoothReduction
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
