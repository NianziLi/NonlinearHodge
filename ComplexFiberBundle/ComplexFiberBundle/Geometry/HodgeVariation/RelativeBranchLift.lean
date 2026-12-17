import ComplexFiberBundle.Geometry.HodgeVariation.CenteredPlotLift
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeBranchCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes SmoothModel Isom OrbitDefect.JointReal

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w uE uO
variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G] {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates
variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    (δ : bundleLabels A genus L s ss)

local instance : TopologicalSpace R.Base := R.top
local notation "F₀" => (ℂ × Coord d)

include hc in
/-- A plot in the regular locus on a chosen smooth bundle type has
local representatives on the original family of projective curves. -/
theorem Compatible.branch_lift (O : FiniteSlices (Representatives.ambient ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr)))
    (hrel : Representatives.RelativeCharts ((LieCharts.ofComplex e L).complexSemisimple ss) c R.φ (fun t => (R.α t).symm) (toModel (SmoothModel.rep δ).pr) R.M)
    (h : Representatives.CenterCharts ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr) O R.T)
    (T : Parameter)
    (v : T.Pts → Marked.SmoothPart F₀ (R.localAtlas ss δ) R.originalCharts (hodgeGroup L) 1)
    (hv : Marked.smoothPlots F₀ (R.localAtlas ss δ) R.originalCharts (hodgeGroup L) 1 R.M T v)
    (x : T.Pts) :
    ∃ W : Set T.Pts, ∃ hW : IsOpen W, x ∈ W ∧
      Marked.families F₀ (R.localAtlas ss δ) R.originalCharts (hodgeGroup L) 1 R.M
        (paramPart T W hW) (fun t => Marked.inclusion F₀ (R.localAtlas ss δ)
          R.originalCharts (hodgeGroup L) 1 (v (pin T W hW t))) := by
  let H := hc.change R
  have ht := H.regular_hol F₀ (R.localAtlas ss δ) (hodgeGroup L) 1 T v hv
  obtain ⟨W,hW,hx,hb,hw⟩ :=
    Representatives.relative_plot_lift ((LieCharts.ofComplex e L).complexSemisimple ss) c R.φ (fun t => (R.α t).symm) (toModel (SmoothModel.rep δ).pr) O
      R.classified hrel h T (fun t => H.regular F₀ (R.localAtlas ss δ) (hodgeGroup L) 1 (v t)) ht x
  let q := fun t => v (pin T W hW t)
  refine ⟨W,hW,hx,hb,?_⟩
  have hq : R.M.plots (paramPart T W hW) (fun t => (q t).1) := hb
  exact (H.represents_iff F₀ hq (fun t => R.localAtlas ss δ (q t).1)
    (hodgeGroup L) 1 (fun t => (q t).2.val.val)).mpr hw

end RadialCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
