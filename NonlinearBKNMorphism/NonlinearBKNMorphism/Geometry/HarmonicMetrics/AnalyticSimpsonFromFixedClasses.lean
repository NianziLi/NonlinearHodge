import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticSimpsonData
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.DonaldsonCorletteFixedClass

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

theorem analyticSimpsonFromFixedClasses
    (hK : let _ := X.analyticAction p
          CompactRealFormVelocity p.G (Corollary513.metricStabilizer
            (X.analyticHolomorphic p) ωY.val))
    (red : let _ := p.connected X.connected
           let c := (cartanExpChart (X.analyticReductive p)).choose
           FixedClasses c (X.analyticMonodromy p)) :
    X.analyticSimpsonData p ωS ωY := by
  let _ := B.connected
  let _ := B.compact
  let _ := B.pathAction
  let _ := B.pathAction_continuous
  let _ := B.pathsSimplyConnected
  let _ := p.connected X.connected
  let _ := X.analyticAction p
  let _ := X.analyticFaithful p
  obtain ⟨h,he,hh,ωXS,hω,hm⟩ := donaldsonCorletteFixedClass B.S p.G X.Y (X.analyticHolomorphic p)
    B.s₀.as (X.analyticMonodromy p) Total.point B.pathCover B.pathDeck ωS ωY hK
    (X.analyticReductive p) red
  exact ⟨h,he,hh,ωXS,hω,nonlinearHiggsCorrespondence B.S p.G X.Y (X.analyticHolomorphic p)
    B.s₀.as (X.analyticMonodromy p) Total.point B.pathCover B.pathDeck ωS ωY
    (X.analyticReductive p) hK ωXS hω,hm⟩

end ReductiveOfKahlerType

end NzLean.NonlinearHarmonicMetrics.Definition520
end
