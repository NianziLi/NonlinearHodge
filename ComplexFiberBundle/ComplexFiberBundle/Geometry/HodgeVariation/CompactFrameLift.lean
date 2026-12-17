import ComplexFiberBundle.Geometry.HodgeVariation.CartanMaximal
import ComplexFiberBundle.Geometry.HodgeVariation.CompactFrameGeometry

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S ι κ ν F : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ConnectedSpace G] {K : Subgroup G} {R : Set P}
    {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) ν}

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {L : ComplexLieChart e}
    {u : FixedTensor ι E (Coord d)}

/-- Smooth lifts to the compact reduction in every prescribed
holomorphic frame. No restriction of the frame domains is required. -/
theorem compact_frame_lift
    (U : FramedAtlas A j (LieCharts.ofComplex e L).dolbeaultCharts u)
    (pr : Principal A D (LieCharts.ofComplex e L).dolbeaultCharts)
    (hg : ComplexSemisimple (LieCharts.ofComplex e L).dolbeaultCharts 1)
    (hu : fixedPair A (LieCharts.ofComplex e L).dolbeaultCharts 1 F u)
    (σ : Cartan L K) (ss : SemisimpleGroup G) (hR : Reduction A K R) :
    ∃ c : κ → ℂ → G, ∀ i z, z ∈ (j.e i).target →
      A.R (c i z) (U.σ i z) ∈ R ∧ ContinuousAt (c i) z ∧
      ∀ m, c i z ∈ ((LieCharts.ofComplex e L).dolbeaultCharts.c m).source →
        ContDiffAt ℝ ∞ ((LieCharts.ofComplex e L).dolbeaultCharts.c m ∘ c i) z :=
  compact_frame_of_maximal (LieCharts.ofComplex e L) U pr hg hu ss (σ.maximal ss) hR

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end