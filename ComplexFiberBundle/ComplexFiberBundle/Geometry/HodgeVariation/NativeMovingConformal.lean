import ComplexFiberBundle.Geometry.HodgeVariation.MovingConformalFamily
import ComplexFiberBundle.Geometry.HodgeVariation.NativeVerticalFamily

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c)

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts

open RelativeJoint.Coordinates Energy.HitchinFirstVariation.Dirichlet.Parametric

/-- A single set of marked coordinate ratios determines conformality
on all the charts used for the moving principal frames, including
their parameter-dependent restrictions. -/
theorem native_moving_conformal {Ω ι ν : Type*} (O : FiniteSlices Ω) (i : O.I)
    (p : Ω → R.Base) {l : CurveAtlas (CurveFiber f s) ι} {ρ : ι → κ}
    (hl : Refines (hc.centerCurve (p (O.label i 0))) l ρ)
    (jm : Coord (O.d i) → CurveAtlas (CurveFiber f s) ν) {ι₁ : ν → κ}
    (hm : ∀ᶠ y in 𝓝 0, Refines (hc.centerCurve (p (O.label i y))) (jm y) ι₁) :
    let _ := R.top
    let π := O.baseExpression i p R.T
    R.T.plots (O.dom i) (p ∘ O.w i) →
    ∀ F : Energy.HitchinFirstVariation.Dirichlet.Parametric.Family (Coord (R.T.dim (p (O.label i 0)))) l,
      BeltramiRatios F π (fun y => hc.centerCurve (p (O.label i y))) →
      ∀ᶠ y in 𝓝 0, movingConformal (jm y) (F.m (π y - π 0)) := by
  intro top π hp F hr
  let _ : CompactSpace (CurveFiber f s) := (compact_regular A s).1
  have hπ : ContinuousAt π 0 := (O.base_analytic i p R.T hp).continuousAt
  have ht := moving_conformal_family F π (fun y => hc.centerCurve (p (O.label i y))) hπ
    (hl.curveCompatible (hc.center_curve_compatible _))
    (Eventually.of_forall fun y => hc.center_curve_compatible _) hr
  filter_upwards [ht,hm] with y hy he
  exact hy.refine he

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
