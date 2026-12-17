import ComplexFiberBundle.Geometry.HodgeVariation.HodgeClassifiedMarking
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonUniversal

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


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {κ : Type*}

def representedCharts (c : ∀ b, κ → OpenPartialHomeomorph (Y b).X ℂ) (b : B) :=
  markedCurveCharts (Y b).mark (c b)

theorem chart_cancellation {P Q Z : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace Z] (a : P ≃ₜ Q) (b : Q ≃ₜ Z) (c : κ → OpenPartialHomeomorph Q ℂ) :
    markedCurveCharts (a.trans b).symm (markedCurveCharts a c) =
      markedCurveCharts b.symm c := by
  funext i
  apply OpenPartialHomeomorph.ext
  · intro x
    change c i (a (a.symm (b.symm x))) = c i (b.symm x)
    rw [a.apply_symm_apply]
  · intro z
    change b (a (a.symm ((c i).symm z))) = b ((c i).symm z)
    rw [a.apply_symm_apply]
  · ext x
    change (x ∈ (univ : Set Z) ∧ a.symm (b.symm x) ∈ (univ : Set P) ∧
      a (a.symm (b.symm x)) ∈ (c i).source) ↔
      x ∈ (univ : Set Z) ∧ b.symm x ∈ (c i).source
    simp

/-- The surface marking cancels from the transported source coordinates.
They are the pullback by the actual holomorphic curve isomorphism. -/
theorem actual_charts
    (I : ∀ t, Iso o (Y (φ t)) (MarkedPoints.curve hx (onRestriction N j) t))
    (c : ∀ b, κ → OpenPartialHomeomorph (Y b).X ℂ)
    (t : ↥N.domain) :
    familyCharts N (representedCharts Y c) φ (surfaceMap N j o hx Y φ I) t =
      markedCurveCharts ((I t).e.trans (j t)).symm (c (φ t)) :=
  chart_cancellation (Y (φ t)).mark ((I t).e.trans (j t)) (c (φ t))

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
