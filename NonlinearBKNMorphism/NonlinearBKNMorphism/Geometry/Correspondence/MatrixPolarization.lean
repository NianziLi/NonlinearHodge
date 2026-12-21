import NonlinearBKNMorphism.Geometry.Correspondence.MatrixReduction
import NonlinearBKNMorphism.Geometry.Correspondence.InvariantPolarization
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianComparison

/-!
# The polarization criterion on the matrix model

An invariant hyperplane curvature in each compact direction suffices.
The Hamiltonian need only be supplied for the original Kähler metric.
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

def Invariant (c : Coordinates L.Y I) : Prop :=
  ∀ v : L.G.Lie, L.G.Tangent (m.group : Set L.G.Points) v.val →
    ∃ ρ Ω, HyperplaneCurvature L c ρ Ω ∧
      ∀ (t : ℝ) (y : L.Y.carrier) (a b : L.Y.model),
        val Ω (flow L v t y)
          ![D L.Y.model L.Y.model (flow L v t) y a, D L.Y.model L.Y.model (flow L v t) y b] =
        val Ω y ![a,b]

variable [Nonempty L.Y.carrier] [PreconnectedSpace L.Y.carrier]
    {m : MatrixMetric L} (r : m.Reduction) [CompactSpace L.Y.carrier]

include r in
theorem Reduction.polarized {c : Coordinates L.Y I} (hc : m.Invariant c) :
    PolarizedHamiltonian L c m.group := by
  let _ := MatrixModel.complexLie.{u} L.G
  have hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action m.form) := by
    rw [← sameStabilizer L m.form]
    exact m.compact
  apply r.data.invariant_polarization (E := MatrixModel.Model.{u} L.G) m.kahler hr
    (MatrixModel.coordinates.{u} L.G) m.inclusion c
  intro v hv
  rw [← sameStabilizer L m.form] at hv
  exact hc v hv

include r in
theorem Reduction.regular {c : Coordinates L.Y I} (hc : m.Invariant c) :
    RegularOrbits (L := L) c :=
  (r.polarized hc).regular m.compact

section Maps
attribute [local instance] comparisonConnected
variable {M : ReductiveOfKahlerType K} [Nonempty M.Y.carrier] [PreconnectedSpace M.Y.carrier]
    {n : MatrixMetric M} (s : n.Reduction) [CompactSpace M.Y.carrier]
    {J : Type} [Fintype J] {a : Coordinates L.Y I} {b : Coordinates M.Y J}
    (ha : m.Invariant a) (hb : n.Invariant b)
    [CompactSpace ((atlas K).Space L)]

include ha hb in
omit [CompactSpace L.Y.carrier] in
/-- The equivalence on the original maps, with both splittings taken
from the given equivariant reductions. -/
def Reduction.correspondence :
    Admissible.Hom L M ≃ r.splitting.reduction.HiggsMaps s.splitting.reduction
      r.splitting.source.h r.splitting.source.reg := by
  let _ : CompactSpace L.Y.carrier := Bochner.ProductCoordinates.compact_fiber (monodromyBundle L)
  exact r.splitting.polarized m.compact n.compact (r.polarized ha) (s.polarized hb) s.splitting

omit [CompactSpace L.Y.carrier] in
theorem Reduction.correspondence_apply (f : Admissible.Hom L M)
    (p : PathCover K) (y : L.Y.carrier) :
    (r.correspondence s ha hb f).val.map ((atlas K).point L p y) =
      (atlas K).point M p (f.val.ψ y) := by
  exact r.splitting.equivariant_apply s.splitting f.val p y

end Maps

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
