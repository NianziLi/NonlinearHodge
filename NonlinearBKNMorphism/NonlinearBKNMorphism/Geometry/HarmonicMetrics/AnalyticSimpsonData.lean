import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticEndpointReductivity
import NonlinearBKNMorphism.Analysis.HarmonicMaps.DonaldsonCorlette
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.NonlinearHiggsCorrespondence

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

/-- Equivariant harmonic reduction of this presentation, the associated
fiber metric with its concrete flat-frame value, and the Simpson identities
for this very metric in the same covering charts. -/
def analyticSimpsonData : Prop :=
  let _ := B.connected
  let _ := B.compact
  let _ := B.pathAction
  let _ := B.pathAction_continuous
  let _ := B.pathsSimplyConnected
  let _ := p.connected X.connected
  let _ := X.analyticAction p
  let _ := X.analyticFaithful p
  let ρ := X.analyticMonodromy p
  let π : B.Paths → B.S.carrier := Total.point
  let hol := X.analyticHolomorphic p
  let K := Corollary513.metricStabilizer hol ωY.val
  let C := fiberCoordinates ρ π B.pathCover.2 B.pathDeck.1.1 B.pathDeck.1.2 X.Y.carrier
  ∃ h : B.Paths → p.G.carrier ⧸ K,
    (∀ (γ : B.Loops) (d : B.Paths), h (γ • d) = ρ γ • h d) ∧
    harmonicOnQuotient B.S p.G π ωS.val K h ∧
    ∃ ωXS : {η : FlatTotal B.Paths ρ X.Y.carrier → Bil X.Y.model //
      (∀ s : B.S.carrier, IsKahler (fun y : X.Y.carrier => η (C.symm (s,y)))) ∧
      SmoothVertical B.S.model ρ π C η},
    IsGHarmonicIntrinsic B.S p.G X.Y hol B.s₀.as ρ π B.pathCover B.pathDeck ωS ωY ωXS ∧
    associatedSimpsonHiggsPair B.S p.G X.Y hol B.s₀.as ρ π B.pathCover B.pathDeck ωS ωY ωXS ∧
    MetricInFrames ρ C ωY.val ωXS.val ∧
    (∀ (d : B.Paths) (g : p.G.carrier), h d = QuotientGroup.mk g →
      flatForm ρ C ωXS.val d = pullTwo ωY.val (fun y : X.Y.carrier => g⁻¹ • y)) ∧
    ∀ (d : B.Paths) (g : p.G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔
      h d = QuotientGroup.mk g

theorem reductive_path_monodromy :
    X.G.ReductiveRep (X.ρ.comp B.basedAut.toMonoidHom) := by
  have he : Set.range (fun γ : B.Loops => ((X.ρ.comp B.basedAut.toMonoidHom) γ).val) =
      Set.range (fun a : B.PiOne => (X.ρ a).val) :=
    B.basedAut.surjective.range_comp (fun a => (X.ρ a).val)
  unfold ReductiveGroup.ReductiveRep
  rw [he]
  exact X.reductive


/-- For a fixed endpoint and a fixed compact real form, an equivariant
harmonic reduction is necessary and sufficient. The reverse implication
constructs the fiber metric and the Simpson operators together. -/
theorem analyticSimpsonData_iff
    (hK : let _ := X.analyticAction p
          CompactRealFormVelocity p.G (Corollary513.metricStabilizer
            (X.analyticHolomorphic p) ωY.val)) :
    X.analyticSimpsonData p ωS ωY ↔
    let _ := B.pathAction
    let _ := X.analyticAction p
    let K := Corollary513.metricStabilizer (X.analyticHolomorphic p) ωY.val
    ∃ h : B.Paths → p.G.carrier ⧸ K,
      (∀ (γ : B.Loops) d, h (γ • d) = X.analyticMonodromy p γ • h d) ∧
      harmonicOnQuotient B.S p.G Total.point ωS.val K h := by
  let _ := B.connected
  let _ := B.compact
  let _ := B.pathAction
  let _ := B.pathAction_continuous
  let _ := B.pathsSimplyConnected
  let _ := p.connected X.connected
  let _ := X.analyticAction p
  let _ := X.analyticFaithful p
  constructor
  · rintro ⟨h,he,hh,_⟩
    exact ⟨h,he,hh⟩
  · rintro ⟨h,he,hh⟩
    obtain ⟨ωXS,hω,hm⟩ := harmonicOrbitDescentIntrinsic B.S p.G X.Y
      (X.analyticHolomorphic p) B.s₀.as (X.analyticMonodromy p) Total.point B.pathCover
      B.pathDeck ωS ωY h he hh
    exact ⟨h,he,hh,ωXS,hω,nonlinearHiggsCorrespondence B.S p.G X.Y (X.analyticHolomorphic p)
      B.s₀.as (X.analyticMonodromy p) Total.point B.pathCover B.pathDeck ωS ωY
      (X.analyticReductive p) hK ωXS hω,hm⟩

end ReductiveOfKahlerType
end NzLean.NonlinearHarmonicMetrics.Definition520
end
