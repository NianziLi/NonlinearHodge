import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonClassify

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPoints
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedGluing
namespace Universal


universe u

variable {s : S} (N : MarkedNeighborhood A s)
    [ChartedSpace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.Plane (CurveFiber f s)]
    {B : Type*} {W : Type u} [TopologicalSpace W] {p : W → ↥N.domain}
    [∀ t, ChartedSpace ℂ (MarkedGluing.Fiber p t)]
    (j : ∀ t, MarkedGluing.Fiber p t ≃ₜ CurveFiber f t.val)
    (o : SurfaceOrientation (CurveFiber f s))
    (hx : ∀ t, ComplexAtlas (MarkedGluing.Fiber p t))
    (Y : B → Curve.{u,_} (CurveFiber f s)) (φ : ↥N.domain → B)
    {ψ : ↥N.domain → Classes.{u,_} o}
    {F : W ≃ MarkedGluing.Pullback (forget o) ψ}

/-- In the coordinates of the actual smooth differential quotient, a
point has the prescribed central character if and only if its germ is
the inverse pullback along the representing marked curve isomorphism.
The latter is extracted from the family map on pointed curves. -/
theorem classified_marking [∀ t : S, ChartedSpace ℂ (CurveFiber f t)]
    (L : ComplexLieChart e)
    (hfix : ∀ x, N.marking.fiber ⟨s,N.mem⟩ x = x)
    (hj : ∀ t, HolomorphicMap (j t) ∧ HolomorphicMap (j t).symm)
    (h : Matches o hx (onRestriction N j) ψ F)
    (hY : ∀ t, classOf o (Y (φ t)) = ψ t) :
    ∃ I : ∀ t, Iso o (Y (φ t)) (MarkedPoints.curve hx (onRestriction N j) t),
      (∀ t, ∀ x : (Y (φ t)).X, (F ((I t).e x).val).val.2 = pointOf o (Y (φ t)) x) ∧
      (∀ t, HolomorphicMap ((I t).e.trans (j t)) ∧
        HolomorphicMap ((I t).e.trans (j t)).symm) ∧
      ∀ (t : ↥N.domain)
        (x : FiberSpace L (curveCoordinates A) t.val)
        (y : FiberSpace L (curveCoordinates A) s),
        ((flatProduct N L).τ
          ⟨x.val,show x.val.val.1 ∈ N.domain by rw [x.property];exact t.property⟩).2 = y ↔
        flatValue x = pullClass (LieCharts.ofComplex e L)
          (surfaceMap N j o hx Y φ I t).symm (flatValue y) := by
  choose I hI using represented_fiber o hx (onRestriction N j) Y φ h hY
  refine ⟨I,hI,fun t => ?_,fun t x y => ?_⟩
  · exact ⟨MarkedMaps.hol_trans (I t).hol (hj t).1,
      MarkedMaps.hol_trans (hj t).2 (I t).inv⟩
  · letI : LocallyPathConnectedSpace (CurveFiber f s) := ChartedSpace.locallyPathConnectedSpace ℂ _
    exact marked_naturality N t _ (marking_homotopy N j o hx Y φ I hfix t) x y

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
