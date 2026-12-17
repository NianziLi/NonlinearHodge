import ComplexFiberBundle.Geometry.HodgeVariation.RelativeBranchLift
import ComplexFiberBundle.Geometry.HodgeVariation.ChosenJointAtlas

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

namespace Relative
variable {ss : SemisimpleGroup G} {δ : bundleLabels A genus L s ss}
local notation "F₀" => (ℂ × Coord d)
local instance : TopologicalSpace (chosen A genus L s).Base := (chosen A genus L s).top

variable {O : FiniteSlices.{uO,_} (Representatives.ambient ((LieCharts.ofComplex e L).complexSemisimple ss) (coordinates A genus L s) (toModel (SmoothModel.rep δ).pr))}

/-- Lift the given plot locally in the branch of the chosen marked atlas. -/
theorem ChosenJointAtlas.branch_lift (h : ChosenJointAtlas.{u,v,uE,uO} A genus L ss s δ O)
    (hrel : Representatives.RelativeCharts ((LieCharts.ofComplex e L).complexSemisimple ss) (coordinates A genus L s) (chosen A genus L s).φ (fun t => ((chosen A genus L s).α t).symm) (toModel (SmoothModel.rep δ).pr) (chosen A genus L s).M)
    (T : Parameter)
    (q : T.Pts → Marked.SmoothPart F₀ ((chosen A genus L s).localAtlas ss δ) (chosen A genus L s).originalCharts (hodgeGroup L) 1)
    (hq : Marked.smoothPlots F₀ ((chosen A genus L s).localAtlas ss δ) (chosen A genus L s).originalCharts (hodgeGroup L) 1 (chosen A genus L s).M T q)
    (x : T.Pts) :
    ∃ W : Set T.Pts, ∃ hW : IsOpen W, x ∈ W ∧
      Marked.families F₀ ((chosen A genus L s).localAtlas ss δ) (chosen A genus L s).originalCharts (hodgeGroup L) 1 (chosen A genus L s).M
        (paramPart T W hW) (fun t => Marked.inclusion F₀ ((chosen A genus L s).localAtlas ss δ)
          (chosen A genus L s).originalCharts (hodgeGroup L) 1 (q (pin T W hW t))) :=
  (compatible A genus L s).branch_lift ss δ O hrel h.charts T q hq x

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
