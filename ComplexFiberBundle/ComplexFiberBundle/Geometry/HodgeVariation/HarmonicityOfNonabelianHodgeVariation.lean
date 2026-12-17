import ComplexFiberBundle.Geometry.HodgeVariation.RelativeLeviTwist
import ComplexFiberBundle.Geometry.HodgeVariation.RankOneIntrinsicTwist

noncomputable section
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation

open DeRhamCharts DeRhamCharts.DifferentialModuli.Comparison
open DeRhamCharts.DifferentialModuli.Comparison.Universal
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve

universe l uE uO

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [T2Space X] [RegularSpace X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (genus : ∀ s : S, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f s) g)

theorem harmonicityOfNonabelianHodgeVariation :
    RankOneIntrinsicTwist (hf:=hf) (family:=family) surj dim ∧
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [ConnectedSpace G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
      (L : ComplexLieChart e) (ss : SemisimpleGroup G),
      Relative.EnergyMetricTwist.{0,0,l,uE,uO} family genus L ss := by
  refine ⟨rankOneIntrinsicTwist (hf:=hf) (family:=family) surj dim genus, ?_⟩
  intro G _ _ _ _ _ d e L ss
  exact Relative.energy_metric_twist family genus L ss

end ComplexFiberBundle.Geometry.HodgeVariation
end
