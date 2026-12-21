import NonlinearBKNMorphism.Geometry.Correspondence.MatrixPolarization
import NonlinearBKNMorphism.Geometry.Correspondence.FlowAverage

/-!
# Moments after compact averaging

No invariance hypothesis on the initial closed form is needed.
The identity concerns the average of its pullbacks and keeps the
averaging measure explicit.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

open ReductiveGroup ProjectiveMonodromy
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
universe u

attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] MatrixModel.topology MatrixModel.atlas
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace lieGroup
  measurable borelSpace continuousAction modelQuotientAction

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}
    {I : Type} [Fintype I] (m : MatrixMetric L)


open MeasureTheory
attribute [local instance] flowBorelSpace flowBorel

variable [Nonempty L.Y.carrier] [PreconnectedSpace L.Y.carrier]
    {m : MatrixMetric L} (r : m.Reduction) [CompactSpace L.Y.carrier]

local notation "V₀" => L.Y.model
local notation "Y" => L.Y.carrier
include r in
theorem Reduction.average_moment (v : L.G.Lie)
    (hv : L.G.Tangent (m.group : Set L.G.Points) v.val)
    (Ω : Subfibrations.TwoForm V₀ Y)
    (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω) :
    let _ := L.G.flowClosure_compact m.group m.compact v hv
    ∃ g : Y → ℝ, ContMDiff 𝓘(ℝ,V₀) 𝓘(ℝ,ℝ) ∞ g ∧
      ∀ y (w : V₀), D V₀ ℝ g y w =
        ∫ k : L.G.flowClosure v, val Ω (L.act k.val y)
          ![D V₀ V₀ (L.act k.val) y (field L v y (chartAt V₀ y y)),
            D V₀ V₀ (L.act k.val) y w] ∂flowHaar L v := by
  let _ := MatrixModel.complexLie.{u} L.G
  let _ := L.G.flowClosure_compact m.group m.compact v hv
  have hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action m.form) := by
    rw [← sameStabilizer L m.form]
    exact m.compact
  have ht : L.G.Tangent (metricStabilizer L.G L.Y L.action m.form) v.val := by
    rw [← sameStabilizer L m.form]
    exact hv
  obtain ⟨g,hg,he⟩ := r.data.invariant_moment (E := MatrixModel.Model.{u} L.G)
    m.kahler hr (MatrixModel.coordinates.{u} L.G) m.inclusion v ht (avgTwo L v Ω)
    (avgTwo_smooth L v Ω hs) (avgTwo_closed L v Ω hs hc) (avgTwo_invariant L v Ω hs)
  exact ⟨g,hg,fun y w => (he y w).trans (avgTwo_apply L v Ω hs y _ _)⟩

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
