import ComplexFiberBundle.Geometry.HodgeVariation.GraphCorrespondence
import ComplexFiberBundle.Geometry.HodgeVariation.GraphExist
import ComplexFiberBundle.Geometry.HodgeVariation.VariableGenusFlat

/-!
The rank-one twisted correspondence for a smooth projective family.
The genus is allowed to vary between components. Both the integral flat
coordinates and the positive Hodge form are constructed on the family.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open ScalarHiggs
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X]

open NzLean.HolomorphicConnections.PolygonEdgePresentation

/-- A common analytic flat presentation and, around every base point,
one graph frame with a locally constant real polarization. On all nearby
fibers this identifies the Higgs and flat points, and recovers the two
twisted identities for every logarithm of every point. -/
def RankOneTwist : Prop :=
  ∃ A : HolomorphicComparison.{0,0,0} f, ∀ s : S,
    ∃ (k : ℕ) (m : LocalGraph hf family k) (Q : RealForm k),
    s ∈ m.dom ∧
    IsFrame (kerReg E D hf (productsOfCurve family)) m.dom (fun t h => m.fieldFrame t h) ∧
    (∀ x y, Q x y = -Q y x) ∧
    ∀ᶠ r in 𝓝 s, ∃ (hr : r ∈ m.dom) (hc : ConnectedSpace (CurveFiber f r)),
      letI := hc
      m.FiberLaw r hr surj dim A Q

/-- The rank-one branch of the twisted Simpson correspondence. -/
theorem rankOneTwistedSimpson
    (genus : ∀ s : S, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f s) g) :
    RankOneTwist (hf := hf) (family := family) surj dim := by
  choose g _ h using genus
  let _ : ∀ r, ConnectedSpace (CurveFiber f r) := fun r => (h r).1
  obtain ⟨A⟩ := variable_flat f family g h
  refine ⟨A,fun s => ?_⟩
  obtain ⟨k,m,hs⟩ := graph_exists (hf := hf) (family := family) surj dim s
  obtain ⟨Q,hQ,hn⟩ := m.polarized_chart s hs surj dim g h
  refine ⟨k,m,Q,hs,m.isFrame_field,hQ,?_⟩
  filter_upwards [m.dom.isOpen.eventually_mem hs,hn] with r hr hnear
  exact ⟨hr,(h r).1,m.fiber_law r hr surj dim A Q hQ hnear⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
