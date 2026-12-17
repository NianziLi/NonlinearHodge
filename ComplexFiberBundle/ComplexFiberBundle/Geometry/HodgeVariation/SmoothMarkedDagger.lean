import ComplexFiberBundle.Geometry.HodgeVariation.CartanCTWAdjoint
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothCTWFields
noncomputable section
open Complex Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open BeltramiEnergy Set Dirichlet Dirichlet.Parametric
open ProductVariation


open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open OrbitDefect OrbitDefect.ProductChart
open DeRhamCharts DeRhamCharts.DifferentialModuli.Comparison
open NzLean.VariationNonabelianHodgeStructure NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable {X ι U : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

theorem marked_dagger_smooth (ss : SemisimpleGroup G) (s : Isom.Cartan L K)
    (m : SliceMotion j U)
    (τ : U → ι → ℂ → Coord d →ₛₗ[starRingEnd ℂ] Coord d)
    (hτ : ∀ i z, z ∈ (j.e i).target → ∃ g : U × ℂ → G, Into ((LieCharts.ofComplex e L).dolbeaultCharts) g (0,z) ∧
      ∀ᶠ p in 𝓝 ((0:U),z), ∀ v, τ p.1 i p.2 v =
        adjointAt ((LieCharts.ofComplex e L).dolbeaultCharts) 1 (g p)
          (s.adjoint (adjointAt ((LieCharts.ofComplex e L).dolbeaultCharts) 1 (g p)⁻¹ v))) :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    letI := hg.chartRing
    letI := hg.chartAlgebra
    SmoothAdjoint j 0 (ctwAdjoint (L:=Coord (LieCharts.ofComplex e L).dim) m τ) := by
  let hg₀ := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg₀.chartRing
  let _ := hg₀.chartAlgebra
  apply ctwAdjoint_smooth (L:=Coord (LieCharts.ofComplex e L).dim)
  intro v i z hz l
  obtain ⟨g,hg,he⟩ := hτ i z hz
  have hl : ContDiff ℝ ∞ l := l.toContinuousLinearMap.contDiff.restrict_scalars ℝ
  apply (hl.contDiffAt.comp (0,z) ((cartanFrame_smooth ss s hg v).of_le
    (by simp))).congr_of_eventuallyEq
  filter_upwards [he] with p hp
  exact congrArg l (hp v)

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
