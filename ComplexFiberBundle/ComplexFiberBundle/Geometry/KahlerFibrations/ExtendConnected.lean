import ComplexFiberBundle.Geometry.KahlerFibrations.ClopenAction
import ComplexFiberBundle.Geometry.KahlerFibrations.ExtendPolarization

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.Component

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {U : TopologicalSpace.Opens Y}

/-- For the actual polarization restricted to an open and closed subspace,
the identity extension is continuous in the compact-open action topologies. -/
theorem extend_continuous (hU : IsClosed (U : Set Y)) :
    letI := actionTopology (evalGroup (polarizedGroup (line U L)))
    letI := actionTopology (evalGroup (polarizedGroup L))
    Continuous (extend (L:=L) hU) := by
  let := actionTopology (evalGroup (polarizedGroup (line U L)))
  let := actionTopology (evalGroup (polarizedGroup L))
  exact clopen_continuous hU (extend (L:=L) hU) (fun g x => extend_in hU g x)
    (fun g _ hx => extend_out hU g hx)

/-- The extension of an element of the identity component belongs to
the identity component of the full polarized automorphism group. -/
theorem extend_component (hU : IsClosed (U : Set Y))
    (g : polarizedGroup (line U L)) :
    letI := actionTopology (evalGroup (polarizedGroup (line U L)))
    letI := actionTopology (evalGroup (polarizedGroup L))
    g ∈ connectedComponent (1 : polarizedGroup (line U L)) →
      extend hU g ∈ connectedComponent (1 : polarizedGroup L) := by
  let := actionTopology (evalGroup (polarizedGroup (line U L)))
  let := actionTopology (evalGroup (polarizedGroup L))
  exact clopen_component hU (extend (L:=L) hU) (fun g x => extend_in hU g x)
    (fun g _ hx => extend_out hU g hx) g

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.Component
end
