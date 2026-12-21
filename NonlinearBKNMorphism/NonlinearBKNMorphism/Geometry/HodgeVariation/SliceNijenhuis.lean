import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalComplexCoordinates

noncomputable section
open Set Filter
open scoped ContDiff Topology
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Nijenhuis tensor evaluated on constant coordinate vector fields. -/
def nijenhuis (J : E → E →L[ℝ] E) (x v w : E) : E :=
  let D := fderiv ℝ J x
  D (J x v) w - D (J x w) v + J x (D w v - D v w)

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
