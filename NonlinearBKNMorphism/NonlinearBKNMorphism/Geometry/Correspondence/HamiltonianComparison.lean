import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveComparison
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianLinearSystem

/-!
# The degree-zero correspondence for polarized Hamiltonian actions

Compactness of the source passes to its fiber. The moments for the
curvatures of the hyperplane metrics yield the projective actions on
the complete linear systems. The path maps below are the original ones.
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

    [CompactSpace M.Y.carrier]
    {H : Subgroup L.G.Points} {J₀ : Subgroup M.G.Points}
    (hH : L.G.CompactRealForm (H : Set L.G.Points))
    (hJ : M.G.CompactRealForm (J₀ : Set M.G.Points))
    (ha : PolarizedHamiltonian L a H) (hb : PolarizedHamiltonian M b J₀)

include hH hJ ha hb in
theorem hamiltonian_onto : Function.Surjective (admissibleEmbedding L M) := by
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact (geometricEquiv a b (ha.regular hH) (hb.regular hJ)).surjective

namespace Splitting

variable (c : Splitting.{u,v} L) (d : Splitting.{u,w} M)

/-- Theorem 1.13 when the compact actions are Hamiltonian for the
curvatures of polarizations on the two compact fibers. -/
def polarized :
    Admissible.Hom L M ≃ c.reduction.HiggsMaps d.reduction c.source.h c.source.reg := by
  let _ : CompactSpace L.Y.carrier := ProductCoordinates.compact_fiber (monodromyBundle L)
  exact (geometricEquiv a b (ha.regular hH) (hb.regular hJ)).trans (c.correspondence d)

theorem polarized_val (f : Admissible.Hom L M) :
    (c.polarized hH hJ ha hb d f).val = (admissibleEmbedding L M f).val := rfl

theorem polarized_symm_val
    (F : c.reduction.HiggsMaps d.reduction c.source.h c.source.reg) :
    (admissibleEmbedding L M ((c.polarized hH hJ ha hb d).symm F)).val = F.val := by
  have h := c.polarized_val hH hJ ha hb d ((c.polarized hH hJ ha hb d).symm F)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem polarized_apply (f : Admissible.Hom L M) (p : PathCover K) (y : L.Y.carrier) :
    (c.polarized hH hJ ha hb d f).val.map ((atlas K).point L p y) =
      (atlas K).point M p (f.val.ψ y) :=
  c.equivariant_apply d f.val p y

theorem polarized_onTotal (f : Admissible.Hom L M) (x : L.Total) :
    (c.polarized hH hJ ha hb d f).val.map ((atlas K).identity L x) =
      (atlas K).identity M (f.val.onTotal x) := rfl

end Splitting
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
