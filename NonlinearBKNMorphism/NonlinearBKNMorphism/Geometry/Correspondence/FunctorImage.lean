import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonComparison
import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicHodge

/-!
# The admissible part of the degree-zero correspondence

After the natural identification of the harmonic metrics, the image
of every admissible map in Theorem 1.13 is its image under the faithful
geometric functor in Theorem 1.4.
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
open ProjectiveMonodromy CategoryTheory

open ComplexFiberBundle.Geometry.HarmonicMetrics

namespace MatrixMetric.Matched

variable {K : KahlerBase.{0}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]
    [Nonempty M.Y.carrier]
    {m : MatrixMetric L} {n : MatrixMetric M}
    {ωS : HiggsGerms.Form K.S} (X : Matched m ωS) (Y : Matched n ωS)
    (P : SimpsonFamily K) (U : P.Frames)

abbrev flatObject (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier] : FlatBundle K :=
  ⟨L⟩

/-- The canonical identification with any chosen family on these sheets. -/
def comparison : X.object P.sheets ≅ (P.geometric U).obj (flatObject L) :=
  (X.gauges P.sheets).metricIso (U (flatObject L))

theorem comparison_apply (t : L.Total) :
    HiggsMorphisms.Hom.map (X.comparison P U).hom (X.identify P.sheets t) =
      (U (flatObject L)).gauged.identify t :=
  (X.gauges P.sheets).transfer_id (U (flatObject L)) t

variable (h : (x : Domain L) →
      Hermitian _ ((inducedJ (monodromyBundle L) X.splitting.reduction.H).J x))
    (reg : SourcePower.Regular X.splitting.reduction.H h)
    (closed : Subfibrations.ClosedTwo (SourcePower.fundamental X.splitting.reduction.H h))
    [CompactSpace ((atlas K).Space L)]

theorem functor_image (f : Admissible.Hom L M) :
    let F := X.correspondence Y P.sheets h reg closed (admissibleEmbedding L M f)
    (show X.object P.sheets ⟶ Y.object P.sheets from F.val) ≫ (Y.comparison P U).hom =
      (X.comparison P U).hom ≫ (P.geometric U).map
        (show flatObject L ⟶ flatObject M from f) := by
  let F := X.correspondence Y P.sheets h reg closed (admissibleEmbedding L M f)
  apply HiggsMorphisms.Hom.ext
  intro z
  obtain ⟨t,rfl⟩ := (X.identify P.sheets).surjective z
  change HiggsMorphisms.Hom.map (Y.comparison P U).hom (F.val.map (X.identify P.sheets t)) =
    HiggsMorphisms.Hom.map ((P.geometric U).map (show flatObject L ⟶ flatObject M from f))
      (HiggsMorphisms.Hom.map (X.comparison P U).hom (X.identify P.sheets t))
  have he : F.val.map (X.identify P.sheets t) = Y.identify P.sheets (f.val.onTotal t) :=
    X.admissible_total Y P.sheets h reg closed f t
  rw [he,Y.comparison_apply,X.comparison_apply,P.geometric_map]

end MatrixMetric.Matched
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
