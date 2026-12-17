import ComplexFiberBundle.Geometry.WeilCriterion.HodgeCoverProjection

noncomputable section

open Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ,ℂ)

variable {S ι : Type} [TopologicalSpace S]

/-- The ordered cup cocycle vanishes modulo scalar coboundaries.
The convention is left deck transformations, with the change from
disc i to disc j applied before the change from j to k. -/
def CupExact (O : ι → Opens S) (x y : ι → ι → ℂ) : Prop :=
  ∃ b : ι → ι → ℂ, ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k →
    b i k = b i j + b j k + x j k * y i j

/-- Differences in the local potentials in a fixed system of frames. -/
def HasJumps (O : ι → Opens S) (g : ι → S → ℂ) (y : ι → ι → ℂ) : Prop :=
  ∀ i j s, s ∈ O i → s ∈ O j → g j s - g i s = y i j

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
