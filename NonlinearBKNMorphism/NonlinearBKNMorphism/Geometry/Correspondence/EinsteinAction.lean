import NonlinearBKNMorphism.Geometry.Correspondence.RicciFrames
import NonlinearBKNMorphism.Geometry.Correspondence.ComponentMoment

/-!
# Equivariant Hamiltonians for Kähler–Einstein model metrics

The moment functions are normalized separately on the connected
components of the reference fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold ContDiff Topology
attribute [local instance] structureAction tensorAction realModel realTower realManifold

universe u

theorem hasAction_of_einsteinFrame {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}
    (m : MatrixMetric L)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : E ≃ₗ[ℂ] L.Y.model) (l : ℝ) (hl : l ≠ 0)
    (ke : RicciVolume.EinsteinFrame L m.form b l) : m.HasAction :=
  m.hasAction_of_component_directions
    (RicciVolume.hamiltonian_directions L m.form m.kahler m.compact b l hl ke)

variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)

/-- Einstein equation with no auxiliary frame or inner product as input. -/
def EinsteinMetric (l : ℝ) : Prop :=
  RicciVolume.EinsteinFrame L m.form (RicciVolume.standardFrame L) l

theorem einsteinMetric_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : E ≃ₗ[ℂ] L.Y.model) (l : ℝ) :
    m.EinsteinMetric l ↔ RicciVolume.EinsteinFrame L m.form b l :=
  RicciVolume.frame_iff L m.form m.kahler _ b l

theorem hasAction_of_einsteinMetric (l : ℝ) (hl : l ≠ 0) (ke : m.EinsteinMetric l) :
    m.HasAction := m.hasAction_of_einsteinFrame (RicciVolume.standardFrame L) l hl ke

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
