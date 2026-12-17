import ComplexFiberBundle.Geometry.HodgeVariation.AutomorphicPeriod

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ComplexConjugate
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.Suspension
namespace ComplexFiberBundle.Geometry.PeriodMaps.Automorphic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace DeckCover

variable {Y C Γ : Type} [TopologicalSpace Y] [TopologicalSpace C]
  [Group Γ] [MulAction Γ C] [LocallyPathConnectedSpace Y] [SimplyConnectedSpace C]
  (P : DeckCover Y C Γ)

variable {Z : Type} [TopologicalSpace Z]

/-- The same covering map and action viewed through a homeomorphism of the
base. In particular the acting group and the covering space are unchanged. -/
def transport (e : Y ≃ₜ Z) : DeckCover Z C Γ where
  p := e ∘ P.p
  cover := P.cover.homeomorph_comp e
  over_base g x := congrArg e (P.over_base g x)
  cont := P.cont
  fiber x y h := P.fiber x y (e.injective h)

theorem period_transport [LocallyPathConnectedSpace Z] (e : Y ≃ₜ Z) (v : TopOne Z) :
    (P.transport e).period v = P.period (pull e e.continuous v) := by
  funext g
  exact (P.period_pull (P.transport e) e e.continuous id continuous_id
    (fun _ => rfl) id (fun _ _ => rfl) v g).symm

end DeckCover
end ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
