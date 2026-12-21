import NonlinearBKNMorphism.Geometry.Correspondence.SmoothSimpsonRealization
import NonlinearBKNMorphism.Geometry.Correspondence.RealizedMaps
import NonlinearBKNMorphism.Geometry.Correspondence.RealizedChange
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyHodge

/-!
# The holomorphic Higgs bundle corresponding to a Hamiltonian suspension

Choose a single harmonic metric for both constructions. All choices of
normalized gauges on the same sheets then give smooth realizations
of the same Cartan splitting.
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

namespace MatrixMetric

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]

/-- The analytic germ construction and the path reduction use the
same metrics and the same displacement on every lifted chart. -/
structure Matched (m : MatrixMetric L) (ωS : HiggsGerms.Form K.S) where
  analytic : HiggsGerms.Reduction L
  base_form : analytic.ωS = ωS
  fiber_form : analytic.ωY = ⟨m.kahler.realForm,m.kahler.realForm_isKahler⟩
  metric : HiggsGerms.FromMetric L analytic
  r : m.SmoothReduction
  harmonic : r.Harmonic
  aligned : r.Aligned analytic

theorem exists_matched (m : MatrixMetric L) (ha : m.HasAction) (ωS : HiggsGerms.Form K.S) :
    Nonempty (Matched m ωS) := by
  obtain ⟨p⟩ := L.G.analyticPresentation
  obtain ⟨R,r,_,hs,hy,hg,hr,h⟩ := m.exists_aligned p ha ωS
  exact ⟨R,hs,hy,hg,r,hr,h⟩

def matched (m : MatrixMetric L) (ha : m.HasAction) (ωS : HiggsGerms.Form K.S) :
    Matched m ωS := Classical.choice (m.exists_matched ha ωS)

namespace Matched

variable {m : MatrixMetric L} {ωS : HiggsGerms.Form K.S} (X : Matched m ωS)
    (A : HiggsGerms.Sheets K)

abbrev splitting : Splitting.{0,0} L := X.r.splitting X.harmonic
abbrev gauges := SimpsonGauges.solution X.analytic A

def realization : Realization X.splitting.reduction :=
  (X.gauges A).smoothRealization X.harmonic X.aligned

theorem smooth : (X.realization A).Smooth :=
  ⟨(X.gauges A).toComplex_smooth,(X.gauges A).fromComplex_smooth⟩

theorem every_smooth (Z : Realization X.splitting.reduction) : Z.Smooth := by
  obtain ⟨A⟩ := HiggsGerms.sheets_exist K
  exact Z.smooth_of_same_reduction (X.realization A) (X.smooth A)

abbrev object : HiggsMorphisms.Object K.S := (X.gauges A).object

abbrev identify : L.Total ≃ (X.object A).total.carrier :=
  (X.gauges A).gauged.identify

theorem onTotal (t : L.Total) :
    (X.realization A).e ((atlas K).identity L t) = X.identify A t := rfl

theorem over_base (t : L.Total) :
    (X.object A).projection (X.identify A t) = (L.projection t).as := rfl

end Matched
end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
