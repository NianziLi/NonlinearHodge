import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSignedNorm
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothOriginalSlices
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open OrbitDefect.BundleTypes
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

variable {C : GeometricChart (R.actualPlots ss)} {x : C.D.Pts}
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts} {r : S}


local notation "Σ₀" => CurveFiber f s
local notation "B₀" => (Pi.basisFun ℂ (Fin d))
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

theorem label_projection
    {δ : bundleLabels A genus L s ss} 
    {O : FiniteSlices.{uO,_} (Representatives.ambient
      ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr))}
    {i : O.I} {x : R.actual ss} {z : Coord (O.d i)}
    (hl : let hg := (LieCharts.ofComplex e L).complexSemisimple ss
      let P := toModel (SmoothModel.rep δ).pr
      let e₀ := Representatives.branchEquiv hg c R.φ (fun y => (R.α y).symm) P
      ∃ v, hc.toMarked ss x = Sigma.mk δ v ∧
        O.label i z = Representatives.forget hg c P (e₀ v).val.1) :
    (O.label i z).1 = R.φ ⟨(hc.negMap ss χ Hₛ x).val.val.1,(hc.negMap ss χ Hₛ x).property⟩ := by
  obtain ⟨v,hv,h⟩ := hl
  rw [h]
  exact (congrArg (fun u => R.φ u.2.1) hv).symm

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
