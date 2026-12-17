import ComplexFiberBundle.Geometry.HodgeVariation.RadialFlatComparison
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeNormalizedCharacter
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDolbeaultProduct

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

variable {X : Type u} {S : Type v} {G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e) (s : S)

abbrev centralSurface :=
  let hn := Common.fiber_nonempty genus
  let _ := charts A hn
  surfaceAtlas (atlas A hn s)

/-- The radial neighborhood and the maps obtained by classifying
its marked curves. The only moduli coordinates here are those
of the flat quotient, with the prescribed marking. -/
structure RadialCoordinates where
  N : MarkedNeighborhood A s
  Base : Type
  [top : TopologicalSpace Base]
  M : ComplexBase ↥N.domain
  T : ComplexBase Base
  φ : ↥N.domain → Base
  α : ∀ t : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f t.val
  hol : ComplexBase.Hol M (Common.base A) Subtype.val
  classified : ComplexBase.Hol M T φ

  oriented : Oriented (centralSurface A genus s)
  basePlots : ∀ (P : Parameter) (p : P.Pts → ↥N.domain),
    (Common.base A).plots P (fun t => (p t).val) → M.plots P p
  homotopy : ∀ t : ↥N.domain,
    (⟨N.marking.between ⟨s,N.mem⟩ t,(N.marking.between ⟨s,N.mem⟩ t).continuous⟩ :
      C(CurveFiber f s,CurveFiber f t.val)).Homotopic ⟨α t,(α t).continuous⟩
  formula : ∀ (t : ↥N.domain) (x : FiberSpace L (curveCoordinates A) t.val)
      (y : FiberSpace L (curveCoordinates A) s),
      ((flatProduct N L).τ
        ⟨x.val,show x.val.val.1 ∈ N.domain by rw [x.property];exact t.property⟩).2 = y ↔
      flatValue x = pullClass (LieCharts.ofComplex e L) (α t).symm (flatValue y)


namespace RadialCoordinates

variable {A genus L s} (R : RadialCoordinates A genus L s)
    {κ : Type*}

abbrev fiberCharts {B W : Type*} [TopologicalSpace W]
    (c : B → κ → OpenPartialHomeomorph W ℂ) := c

theorem base_iff (P : Parameter) (p : P.Pts → ↥R.N.domain) :
    R.M.plots P p ↔ (Common.base A).plots P (fun t => (p t).val) :=
  ⟨fun hp => R.hol.map hp,R.basePlots P p⟩

end RadialCoordinates

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
