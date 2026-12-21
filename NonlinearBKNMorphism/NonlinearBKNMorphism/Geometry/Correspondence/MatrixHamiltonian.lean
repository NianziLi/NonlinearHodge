import NonlinearBKNMorphism.Geometry.Correspondence.OrbitMoment
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixDirection
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixPluriharmonic
import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveHamiltonian

/-!
# Hamiltonian directions and the harmonic bundle on a suspension

For a connected fibre the existence of Hamiltonians for individual
directions recovers the equivariant smooth moment map. In particular
the same hypothesis suffices for the projective comparison and for
the splitting constructed from a principal metric.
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


namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)

attribute [local instance] cosetAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)



open ProjectiveMonodromy

theorem hasAction_of_directions [PreconnectedSpace L.Y.carrier]
    (h : HamiltonianDirections L m.group m.form) : m.HasAction := by
  let F : Y → V →ₗ[ℝ] V →ₗ[ℝ] ℝ := fun y => bilinear (val m.kahler.asTwoForm y)
  have sk (y : Y) (v w : V) : F y v w = -F y w v := by
    change (m.form.eval (y,v,w)).im = -(m.form.eval (y,w,v)).im
    rw [m.kahler.hermitian y v w]
    simp
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨⟨F,sk,fun _ => 0,contMDiff_const,?_,?_⟩,fun _ _ _ => rfl⟩
    · exact fun _ y => isEmptyElim y
    · exact fun y => isEmptyElim y
  · exact ⟨OrbitMoment.fromDirections (K := m.group) (Z := m.algebra)
      (Classical.choice hY) F sk m.preserves (m.direction_moment h),fun _ _ _ => rfl⟩

theorem hasAction_iff_directions [PreconnectedSpace L.Y.carrier] :
    m.HasAction ↔ HamiltonianDirections L m.group m.form :=
  ⟨HasAction.directions,m.hasAction_of_directions⟩

namespace PrincipalMetric
variable {m} [Nonempty L.Y.carrier] [PreconnectedSpace L.Y.carrier]
    (r : m.PrincipalMetric)

def splittingOfDirections (h : HamiltonianDirections L m.group m.form) :
    Splitting.{u,u} L :=
  r.splitting (m.hasAction_of_directions h).choose (m.hasAction_of_directions h).choose_spec

end PrincipalMetric

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
