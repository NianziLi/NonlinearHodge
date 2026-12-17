import ComplexFiberBundle.Geometry.HodgeVariation.GeometricComponentChart
import ComplexFiberBundle.Geometry.HodgeVariation.ModelFibrationCharts
import ComplexFiberBundle.Geometry.HodgeVariation.OriginalCurveCharts
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonOriginalMatch

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.ProductChart OrbitDefect.Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace Relative
variable (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type w} (c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ)

/-- Replacing the original curve atlas by the moving marked atlas
preserves precisely the parameter families of the quotient. -/
theorem recode_plot (a : Changes R c) (s : S) (P : Parameter) (q : P.Pts → Actual ss R s) :
    actualPlots ss R s P q ↔ (R s).plots ss (c s) P (fun t => recode ss R c a s (q t)) :=
  (a s).total_iff (bundles ss R s) (hodgeGroup L) 1 P q

end Relative

namespace RadialCoordinates
variable (R : RadialCoordinates A genus L s) (ss : SemisimpleGroup G)
    {κ : Type w} (c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)

/-- Use the actual representative of the chosen label, so the underlying
principal bundle is unchanged. -/
abbrev relativeBranch (δ : bundleLabels A genus L s ss) :=
  let _ := R.top
  Representatives.relative ((LieCharts.ofComplex e L).complexSemisimple ss) c
    R.φ (fun t => (R.α t).symm) (toModel (SmoothModel.rep δ).pr) R.M

variable {R c}

/-- Recode the actual Dolbeault chart, then restrict its open coordinate
domain to the component of the chosen point. -/
theorem Compatible.branch_chart (hc : R.Compatible c)
    (C : GeometricChart (R.actualPlots ss)) (x : C.D.Pts) :
    ∃ (δ : bundleLabels A genus L s ss) (B : GeometricChart (R.relativeBranch ss c δ))
      (b : B.D.Pts) (z : Coord C.D.dim → Coord B.D.dim),
      z x.val = b.val ∧ AnalyticAt ℂ z x.val ∧ Function.Bijective (fderiv ℂ z x.val) ∧
      ∀ᶠ t in 𝓝 x.val, z t ∈ B.D.region ∧
        hc.toMarked ss (coord C x t) = Sigma.mk δ (coord B b (z t)) := by
  let _ := R.top
  let D := ChangePlots.chart (hc.toMarked ss) (hc.test ss) C
  have h₁ (δ : bundleLabels A genus L s ss) : ParamStable (R.relativeBranch ss c δ) := by
    intro P Q a k ha hk
    exact Descent.stable _ _ _ _ _ ha hk
  have h₂ (δ : bundleLabels A genus L s ss) : Descent.Local (R.relativeBranch ss c δ) := by
    intro P a ha
    exact Saturated.locality _ _ _ ha
  exact component_chart (r := R.relativeBranch ss c) h₁ h₂ D x

end RadialCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
