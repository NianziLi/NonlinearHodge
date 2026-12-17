import ComplexFiberBundle.Geometry.Mabuchi.RelativePolarizedHarmonicForm
import ComplexFiberBundle.Geometry.Mabuchi.SmoothReductionSections
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep PrincipalTotal evaluateP)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (pullTwo)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical flatForm principalForm)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer MetricInFrames)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [T2Space Y] [SecondCountableTopology Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [IsTopologicalGroup G.carrier]
  [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {ι : Type*} {L : LineAtlas n Y ι}

local notation "V" => Coord n
local notation "F" => fiberManifold n Y

open private at_chart from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMomentTransfer
open private jointEvaluationAt from ComplexFiberBundle.Geometry.Mabuchi.IdentityPolarizedAction

omit [T2Space Y] [SecondCountableTopology Y] in
theorem tensorUnique {θ θ' : Y → Form V} (h : Represents θ om) (h' : Represents θ' om) :
    θ = θ' := by
  funext y
  obtain ⟨c,hc,hy,_,hd,_⟩ := at_chart (n := n) y
  have e := (h c _ hc).trans (h' c _ hc).symm
  unfold pullAlong at e
  rw [hd,hy] at e
  exact e

omit [T2Space Y] [SecondCountableTopology Y] in
/-- Joint holomorphicity on the product in the differential convention
used by the holomorphic associated bundle. -/
theorem identityJoint (A : PolarizedAction L (complexFrame G)) :
    letI := identityAction A
    MDifferentiable ((𝓘(ℂ,G.model)).prod (𝓘(ℂ,V))) 𝓘(ℂ,V)
      (fun z : (identityManifold G).carrier × Y => z.1 • z.2) := by
  let _ := identityAction A
  intro x
  let a := chartAt G.model x.1
  let b := chartAt V x.2
  have ha : x.1 ∈ a.source := mem_chart_source _ _
  have hb : x.2 ∈ b.source := mem_chart_source _ _
  let c := fun z : (identityManifold G).carrier × Y => (a z.1,b z.2)
  have hc : MDifferentiableAt ((𝓘(ℂ,G.model)).prod (𝓘(ℂ,V))) 𝓘(ℂ,G.model × V) c x := by
    apply (mdifferentiableAt_prod_module_iff c).mpr
    exact ⟨ (((mdifferentiable_chart (I := 𝓘(ℂ,G.model)) x.1).mdifferentiableAt ha).comp x
      mdifferentiableAt_fst),
        (((mdifferentiable_chart (I := 𝓘(ℂ,V)) x.2).mdifferentiableAt hb).comp x mdifferentiableAt_snd)⟩
  have hf : MDifferentiableAt 𝓘(ℂ,G.model × V) 𝓘(ℂ,G.model) Prod.fst (c x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hg : MDifferentiableAt 𝓘(ℂ,G.model × V) 𝓘(ℂ,V) Prod.snd (c x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have da := (mdifferentiable_chart (I := 𝓘(ℂ,G.model)) x.1).mdifferentiableAt_symm
    (a.map_source ha)
  have db := (mdifferentiable_chart (I := 𝓘(ℂ,V)) x.2).mdifferentiableAt_symm (b.map_source hb)
  have du := ((identity_contMDiff G).mdifferentiable (by simp) _).comp _ da
  have dj := jointEvaluationAt A _ _ (c x)
    (du.comp (f := Prod.fst) (c x) hf) (db.comp (f := Prod.snd) (c x) hg)
  apply (dj.comp x hc).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (a.open_source.eventually_mem ha),
    continuousAt_snd.eventually (b.open_source.eventually_mem hb)] with z hz hw
  change z.1 • z.2 = (a.symm (a z.1)) • (b.symm (b z.2))
  rw [a.left_inv hz,b.left_inv hw]

omit [T2Space Y] [SecondCountableTopology Y] in
/-- Recover the tensor in a flat frame by composing a reduced frame with
the inverse of its group coordinate. -/
theorem flatFramePullback {X : ComplexManifold.{0}} (j : Y → X.carrier)
    (η : X.carrier → Form X.model) {θ : Y → Form V} (hθ : Represents θ om)
    (b : Bihol n Y) (q : Y → X.carrier)
    (hq : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,X.model) q)
    (eq : q ∘ b.e = j) (hr : Represents (pullAlong V q η) om) :
    pullAlong V j η = pullTwo θ b.e := by
  rw [bihol_pullTwo,← tensorUnique hr hθ]
  funext y
  rw [pullAlong_comp (b.hol y) (hq _) η,eq]


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
