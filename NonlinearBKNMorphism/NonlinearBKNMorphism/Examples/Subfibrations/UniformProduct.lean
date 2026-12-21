import NonlinearBKNMorphism.Examples.Subfibrations.ProductHarmonicData

/-!
# The coupling form of the harmonic product charts

The curvature potential of the product charts vanishes because the
comoment vanishes. The general coupling construction therefore gives
precisely the pullback of the Kähler form of the fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection
open Coupling Coupling.LocalField Sections Graphs Graphs.Hamiltonian Bochner TopologicalSpace
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open scoped Manifold ContDiff

variable {S Y : Type*} {E : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] [Nonempty Y]
    [T2Space S] [SecondCountableTopology S] [T2Space Y] [SecondCountableTopology Y]

attribute [local instance] curveCharts curveProductManifold productFiberReal productFiniteReal
  productBaseSmooth

local notation "P" => productBundle S Y E
local notation "R" => productConnection S Y E
local notation "A₀" => ℂ × E


variable [Nontrivial E]
    {ΩY : Subfibrations.TwoForm E Y}
    (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (hc : Subfibrations.ClosedTwo ΩY)

attribute [local instance] diskComplete chartsModule chartsTower

local notation "g₀" => productFiberMetric S hY hc
local notation "q₀" => productHarmonicCharts (S := S) hY hc

/-- The basic correction and curvature potential both vanish. -/
theorem product_potential :
    realPotential (q₀).presentation = 0 := by
  funext x
  apply Global.two_ext (A := ℂ)
  intro a b
  let u := axisCoord x.1 a
  let v := axisCoord x.1 b
  have h := ((q₀).action.represents x.1 u v x (mem_chart_source _ _)).2
  rw [Global.coefficients, Global.eval_comp] at h
  change realPotential (q₀).presentation x
      ![Global.baseAxis x.1 u x.1,Global.baseAxis x.1 v x.1] =
    (trivialComoment S Y E).value (Global.curvatureAxis R x.1 u v) x at h
  rw [trivial_comoment_value] at h
  unfold u v at h
  rw [GeometricData.center_axis, GeometricData.center_axis] at h
  exact h

theorem product_coupling : (q₀).coupling = productForm S ΩY := by
  funext x
  apply Global.two_ext (A := A₀)
  intro a b
  change Global.val (couplingTwo g₀ R (realPotential (q₀).presentation)) x ![a,b] =
    Global.val (productForm S ΩY) x ![a,b]
  refine (couplingTwo_eval g₀ R (realPotential (q₀).presentation) x a b).trans ?_
  rw [product_potential (S := S) hY hc]
  let V := verticalProjection R x
  have vert (v : A₀) : (V v).val.2 = v.2 :=
    sub_zero _
  change Global.val (productForm S ΩY) x ![(V a).val,(V b).val] - 0 =
    Global.val (productForm S ΩY) x ![a,b]
  erw [sub_zero, productForm_apply ΩY x (V a).val (V b).val, productForm_apply ΩY x a b, vert a, vert b]

theorem product_corrected :
    Corrected (q₀).presentation (productForm S ΩY) 0 := by
  rw [← product_coupling (S := S) hY hc]
  exact (q₀).corrected

end NonlinearBKNMorphism.Subexamples.MultiSection
