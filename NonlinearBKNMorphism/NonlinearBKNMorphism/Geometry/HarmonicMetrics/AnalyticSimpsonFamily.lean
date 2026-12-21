import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticSimpsonFromFixedClasses
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdjointFixedClasses
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FlatSheetFibers
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SmoothSimpsonCoefficients

noncomputable section
open NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (Bil pullTwo)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical flatForm principalForm)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (MetricInFrames)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Geometry.HarmonicMetrics
namespace NzLean.NonlinearHarmonicMetrics.Definition520
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B) (p : X.G.AnalyticPresentation)
  (ωS : {w : B.S.carrier → Bil B.S.model // IsKahler w})
  (ωY : {w : X.Y.carrier → Bil X.Y.model // IsKahler w})

namespace ReductiveOfKahlerType

/-- The adjoint fixed-class property is a consequence of the original
Definition 5.20 representation, including after the based-loop identification. -/
theorem analyticSimpsonCorrespondence
    (hK : let _ := X.analyticAction p
          CompactRealFormVelocity p.G (Corollary513.metricStabilizer
            (X.analyticHolomorphic p) ωY.val)) :
    X.analyticSimpsonData p ωS ωY := by
  let _ := p.connected X.connected
  exact X.analyticSimpsonFromFixedClasses p ωS ωY hK
    (p.adjointFixedClasses (X.analyticReductive p) _ X.reductive_path_monodromy)

end ReductiveOfKahlerType

/-- A single choice of the base form works for every endpoint in every
matrix presentation, with the original monodromy and path covering. -/
theorem analyticSimpsonFamily (B : KahlerBase.{0}) :
    ∃ ωS : {w : B.S.carrier → Bil B.S.model // IsKahler w},
      ∀ (X : ReductiveOfKahlerType B) (p : X.G.AnalyticPresentation),
        ∃ ωY : {w : X.Y.carrier → Bil X.Y.model // IsKahler w},
          let _ := X.analyticAction p
          CompactRealFormVelocity p.G (Corollary513.metricStabilizer
            (X.analyticHolomorphic p) ωY.val) ∧ X.analyticSimpsonData p ωS ωY := by
  obtain ⟨ωS,hs⟩ := analyticEndpointMetrics B
  refine ⟨ωS,fun X p => ?_⟩
  obtain ⟨ωY,hK⟩ := hs X p
  exact ⟨ωY,hK.velocity,X.analyticSimpsonCorrespondence p ωS ωY hK.velocity⟩

end NzLean.NonlinearHarmonicMetrics.Definition520
end
