import ComplexFiberBundle.Geometry.HodgeVariation.RadialFiberMark
import ComplexFiberBundle.Geometry.PeriodMaps.SmoothProjectiveFamilyCharts

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective

set_option maxHeartbeats 2400000
variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)
  {s t : S}

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts

/-- The marking is the actual radial trivialization.  In particular it
uses no new identification of the underlying surfaces on the fibers. -/
theorem radial_marking (s : S)
    (g : ℕ) (hg : 2 ≤ g) (genus : ∀ t, HasGenus (CurveFiber f t) g) :
    let hn := Common.fiber_nonempty (f := f) (fun t => ⟨g,hg,genus t⟩)
    let P := A.localChart s
    let _ := charts A hn s
    let _ := smoothCharts (CurveFiber f s)
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Base (A.baseDimension s)) r ⊆ P.e.target ∧
      IsOpen (P.neighborhood r) ∧ ∃ hs : s ∈ P.neighborhood r,
      ∃ T : ProductChart P.charts r,
      ∃ M : Marking f s (P.neighborhood r),
        P.Realizes hs T M.chart ∧
        (∀ x, M.fiber ⟨s,hs⟩ x = x) ∧
        ∀ u : ↥(P.neighborhood r),
          let _ := charts A hn u.val
          DirectMark (orientation (atlas A hn s)) (M.fiber u) := by
  let hn := Common.fiber_nonempty (f := f) (fun t => ⟨g,hg,genus t⟩)
  let P := A.localChart s
  obtain ⟨r,hr,hsub,ho,hs,T,F,hF⟩ := smoothRadialCurveTrivialization f A g hg genus s
  have hc := chartContinuous P A.continuous hs T F hF
  let M : Marking f s (P.neighborhood r) :=
    ⟨F,hF.1,hF.2.2.2.1,continuous_subtype_val.comp hc.1,continuous_snd.comp hc.2⟩
  refine ⟨r,hr,hsub,ho,hs,T,M,hF,fun x => Subtype.ext (hF.2.1 x),?_⟩
  intro u
  exact fiber_mark A hn (M.fiber u) T u.property (fun y => hF.2.2.1 (u,y))

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
