import NonlinearBKNMorphism.Geometry.Correspondence.FanoSplitting
import NonlinearBKNMorphism.Geometry.Correspondence.FanoModel

/-!
# Fano sections from the Kähler–Einstein reference metric

The Einstein condition is imposed only on the one reference manifold.
The compact reduction charts identify the metric of each fiber of the
path quotient with this metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open HarmonicMetric

universe u v
attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel chartsModule chartsTower
set_option maxHeartbeats 3400000
open ProjectiveMonodromy
open Coupling.Global GeometricData



set_option synthInstance.maxHeartbeats 350000
set_option maxSynthPendingDepth 6

namespace MatrixMetric

open VerticalDet ComplexCoordinates
attribute [local instance] structureAction tensorAction
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction cosetAction

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]
    (m : MatrixMetric L)
    (h : HilbertModel L.Y.model)

local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)

/-- The usual equation on holomorphic coordinate germs in Y. -/
def Einstein (l : ℝ) : Prop :=
  let _ := h.aligned
  ModelEinstein (fun y v w => m.form.eval (y,v,w)) l

theorem isometries (r : m.SmoothReduction) :
    let _ := h.aligned
    ModelIsometries r.metric (fun y v w => m.form.eval (y,v,w)) := by
  intro hh x
  let i := r.charts.atPoint x
  refine ⟨i.fiber,?_⟩
  filter_upwards [i.c.open_source.eventually_mem (r.charts.mem x)] with y hy
  refine ⟨i.fiber_diff hy, r.data.fiber_complex i y hy,?_⟩
  intro v w
  have e := (r.closed_inducing.2.2.1.restricts y v w).symm
  refine e.trans ?_
  have hi := r.charts.vertical i hy v.val w.val v.property w.property
  exact hi.trans (r.data.model _ _ _)

variable (r : m.SmoothReduction) (hr : r.Harmonic)

local notation "Q" => MatrixMetric.SmoothReduction.splitting r hr

variable (l : ℝ) (hl : 0 < l) (ke : m.Einstein h l)

include ke in
theorem einstein_on_quotient
    (C : BaseCover (dolbeaultJ (monodromyBundle L) (r.splitting hr).dolbeault))
    (hC : C.toCover.Smooth) : (Q).Einstein h C hC l := by
  let _ := h.aligned
  have hz (y : L.Y.carrier) (v : V) : m.form.eval (y,0,v) = 0 := by
    rw [m.kahler.hermitian]
    simpa using congrArg star (m.kahler.smul 0 y v v)
  have hi := m.isometries h r
  exact einstein_of_isometries (fun y a b => m.kahler.smul Complex.I y a b) C hC hz hi ke

include hl ke in
/-- Theorem 1.5 for the given monodromy, with a smooth complex atlas
for the harmonic connection. No metric or operator on the total space
is assumed in the Einstein condition. -/
theorem fano_of_model [Nontrivial L.Y.model]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    (T : Cover (inducedJ (monodromyBundle L) (Q).H).endomorphism Z)
    (hT : T.Smooth) (hn : 0 < Module.finrank ℂ K.S.model) :
    ∃ (C : BaseCover (dolbeaultJ (monodromyBundle L) (Q).dolbeault))
      (hC : C.toCover.Smooth), (Q).Fano h C hC := by
  obtain ⟨C,hC⟩ := baseCover_exists T
  have he := (Q).dolbeault_eq
  have ha' : ∃ C : BaseCover (dolbeaultJ (monodromyBundle L) (Q).dolbeault),
      C.toCover.Smooth := by
    rw [← he]
    exact ⟨C,hC hT⟩
  obtain ⟨R,hR⟩ := ha'
  let _ : Nontrivial (r.splitting hr).model := (inferInstance : Nontrivial L.Y.model)
  exact ⟨R,hR,(r.splitting hr).fano h R hR l hl
    (m.einstein_on_quotient h r hr l ke R hR) hn⟩

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
