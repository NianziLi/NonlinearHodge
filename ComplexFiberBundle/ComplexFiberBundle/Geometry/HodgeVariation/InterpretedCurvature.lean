import ComplexFiberBundle.Geometry.HodgeVariation.FlatReading
import ComplexFiberBundle.Geometry.HodgeVariation.ChernCoefficient
import ComplexFiberBundle.Geometry.HodgeVariation.HorizontalFrameVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

local notation "Λ" => LieCharts.ofComplex e L
local notation "H₀" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)
variable {Q E S ι κ α F : Type*}
    [TopologicalSpace Q] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F]
    {A : Atlas Q E S G ι} {D : Charts S (Fin 2 → ℝ) α}
    {j : CurveAtlas S κ} {u : FixedTensor ι E (Coord d)} {R : Set Q}
    {i : κ} {z : ℂ}


/-- A compact reduction interpreting the flat reading of the scaled
tensor satisfies the Chern curvature equation in every original frame. -/
theorem interpreted_curvature (U : FramedAtlas A j H₀ u) (pr : Principal A D H₀)
    (hg : ComplexSemisimple H₀ 1) (hu : fixedPair A H₀ 1 F u)
    (hj : CurveCompatible j D) (σ : Cartan L K) (hR : Reduction A K R)
    {c : κ → ℂ → G}
    (hc : ∀ i z, z ∈ (j.e i).target → A.R (c i z) (U.σ i z) ∈ R ∧ ProductChart.Into H₀ (c i) z)
    {a : Connection Λ S} {W : Frame A}
    (hread : Interprets A (rescale higgsFactor u) R H₀ 1 σ.adjoint a W) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ (P : HiggsData (U.asAdjoint pr hg)),
    (∀ i z, z ∈ (j.e i).target → P.H.a i z = U.φ i z) →
    (∀ i z, z ∈ (j.e i).target → ∀ g, A.R g (U.σ i z) ∈ R →
      ∀ v, P.dag i z v = adjointAt H₀ 1 g (σ.adjoint (adjointAt H₀ 1 g⁻¹ v))) →
    (∀ i z, z ∈ (j.e i).target → ∀ v,
      P.reduction.frame i z v = adjointAt H₀ 1 (c i z) v) →
    ∀ i z, z ∈ (j.e i).target →
      DbarAt (chernCoefficient P H₀ 1 c i) z ⁅higgsPart P i z,adjointPart P i z⁆ := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro P hφ hdag hframe
  have hc' (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target) := (hc i z hz).2
  refine curvature_of_interpreted_velocity U pr hg hread P
    (B := chernCoefficient P H₀ 1 c) (chernCoefficient_smooth hg P c hc')
    (chernCoefficient_metric hg P c hc' hframe) ?_
  intro i z hz f hproj hflat
  exact flat_frame_velocity U pr hg hu hj σ hR hc P hz (hφ i z hz) (hdag i z hz) hproj hflat

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end