import NonlinearBKNMorphism.Geometry.Correspondence.LineSplitting
import NonlinearBKNMorphism.Geometry.Correspondence.CompactLieGroup

/-!
# Matrix models for the harmonic reduction of a suspension

The Kähler tensor from the definition of the representation determines
the compact subgroup, its topology, its smooth charts, its Borel space
and the ambient Lie group. On these canonical models the only principal
equations needed for the splitting are the real line trace and commutation
of holomorphic components.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

/-- A choice of the tensor witnessing the Kähler-type hypothesis. -/
structure MatrixMetric where
  form : SuspendedMetric.Tensor L.Y
  kahler : SuspendedMetric.Kahler L.Y form
  compact : L.G.CompactRealForm (stabilizer L form)

def matrixMetric : MatrixMetric L := by
  let w := exists_model L
  exact ⟨w.choose,w.choose_spec.1,w.choose_spec.2⟩

namespace MatrixMetric
open ReductiveGroup

variable {L} (m : MatrixMetric L)

abbrev group := stabilizer L m.form
abbrev algebra := L.G.compactLie m.group

@[instance_reducible] def groupTopology : TopologicalSpace m.group :=
  L.G.subgroupTopology m.group

attribute [local instance] groupTopology

@[instance_reducible] def groupCharts : ChartedSpace m.algebra m.group :=
  CompactAtlas.atlas L.G m.group m.compact

attribute [local instance] groupCharts

theorem topologicalGroup : IsTopologicalGroup m.group :=
  L.G.subgroup_topologicalGroup m.group

theorem compactSpace : CompactSpace m.group :=
  L.G.subgroup_compactSpace m.group m.compact.1

theorem lieGroup : LieGroup 𝓘(ℝ,m.algebra) ∞ m.group :=
  CompactAtlas.lieGroup L.G m.group m.compact

@[instance_reducible] def measurable : MeasurableSpace m.group := borel m.group

attribute [local instance] measurable

theorem borelSpace : BorelSpace m.group := ⟨rfl⟩

theorem inclusion : ContMDiff 𝓘(ℝ,m.algebra) 𝓘(ℝ,MatrixModel.Model.{u} L.G) ∞
    (fun k : m.group => k.val) :=
  CompactAtlas.inclusion_lift.{u} L.G m.group m.compact

theorem smoothAction :
    ContMDiffSMul 𝓘(ℝ,m.algebra) 𝓘(ℝ,L.Y.model) ∞ m.group L.Y.carrier := by
  let _ := MatrixModel.complexLie.{u} L.G
  exact smoothSubgroupAction L (MatrixModel.coordinates.{u} L.G) m.group m.inclusion

theorem continuousAction : ContinuousSMul m.group L.Y.carrier :=
  ⟨m.smoothAction.contMDiff_smul.continuous⟩

attribute [local instance] topologicalGroup compactSpace lieGroup borelSpace continuousAction

@[instance_reducible] private def modelQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance modelQuotientAction : MulAction L.G.Points (L.G.Points ⧸ m.group) :=
  modelQuotient _

variable [Nonempty L.Y.carrier]

/-- The remaining geometric data on the canonical models.
The lift, its principal curvature, the Hamiltonian action and the local
Cartan charts belong to the chosen equivariant reduction. -/
structure Reduction where
  orbit : PathCover K → L.G.Points ⧸ m.group
  equivariant : ∀ γ : K.PiOne, ∀ p : PathCover K, orbit (γ • p) = L.ρ γ • orbit p
  data : ReductionData L m.form orbit equivariant (Z := m.algebra)
  charts : Chart.Cover data.associated
  cartan : data.CartanCharts m.kahler charts
  harmonic : data.LineEquations m.kahler charts cartan (MatrixModel.Model.{u} L.G)

/-- Passage to the operator splitting, with no choice of Lie group
structures, infinitesimal action inverse or dual curvature constraint. -/
def Reduction.splitting {m : MatrixMetric L} (r : m.Reduction) : Splitting.{u,u} L := by
  let _ := MatrixModel.complexLie.{u} L.G
  let _ := MatrixModel.realLie.{u} L.G
  let _ := MatrixModel.sigmaCompact L.G
  have hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action m.form) := by
    rw [← sameStabilizer L m.form]
    exact m.compact
  exact r.data.splittingOfLines m.kahler r.charts r.cartan
    (MatrixModel.coordinates.{u} L.G) m.inclusion hr r.harmonic

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
