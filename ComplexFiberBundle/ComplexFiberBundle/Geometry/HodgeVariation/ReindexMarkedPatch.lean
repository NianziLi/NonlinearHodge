import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCoordinatesBaseChange
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveHodgePatch
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e) (s : S)


open DiskParametrix.ProductComparison DiskParametrix

namespace RadialCoordinates
variable {A genus L s}

/-- The actual parameter homeomorphism of a projective patch preserves
plots. Reindexing the universal family by it therefore gives marked
coordinates on the parameter space of the radial comparison. -/
theorem patch_marked (R : RadialCoordinates A genus L s) :
    let hn := Common.fiber_nonempty genus
    let _ := charts A hn
    let _ := smoothCharts (CurveFiber f s)
    let _ := R.top
    let o := orientation (atlas A hn s)
    ∀ {g : ℕ} (D : UnifiedDiskPatch.{u,u} o g)
      (i : R.Base ≃ₜ D.R.base),
      (∀ P p, R.T.plots P p ↔ (manifoldBase D.R.base (3*g-3)).plots P (i ∘ p)) →
      ProductChart.MarkedCoordinates R.T (centralSurface A genus s)
        (fun b => D.R.familyCharts D.m (i b)) := by
  intro hn hC hR hT o g D i hp
  have h : ComplexBase.Hol R.T (manifoldBase D.R.base (3*g-3)) i :=
    ComplexBase.hol_of_plots i.continuous (fun P p => (hp P p).mp)
  have hc := (UnifiedDiskPatch.marked_atlas (atlas A hn s) D).2.1
  exact hc.rebase h

end RadialCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
