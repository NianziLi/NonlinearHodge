import NonlinearBKNMorphism.Geometry.Correspondence.SmoothSourcePower
import NonlinearBKNMorphism.Geometry.Correspondence.FiniteAtlas
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

/-!
# Balanced source charts from a Hermitian form

In a product chart the weighted bivector is determined by the inverse
of the fundamental form. Closedness of its complementary exterior
power gives divergence zero. The Gram density on that chart is the
coordinate expression of the original metric volume.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

open MeasureTheory Coupling Transgression

open Sections SmoothMorphism Bochner
open NzLean.DifferentialGeometry.Definition216

namespace SourcePower

open Hamiltonian Bochner.ProductCoordinates NzLean.RelativelyKahlerFibrations.Definition42

variable (H : RealConnection B V P.f)
    (g₁ : FiberwiseKahlerMetric P) (g₂ : FiberwiseKahlerMetric Q)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MeasurableSpace S] [MeasurableSpace Y]
    {σ : Measure S} {τ : Measure B} {δ : Measure Y} {dV : Measure V}
    {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    (R : ProductCoordinates A C P.f)
    (reg : Regular H h)
    (hn : 0 < sourceDim B V)
    (hd : Closed H g₁ h (productBasis A C))

local notation "m" => bundleMetric H g₁ g₂ h
local notation "J₁" => inducedJ P H
local notation "b₀" => productBasis A C
local notation "n₀" => sourceDim B V

variable {μ : Measure X} {ν : Measure (B × V)} (T : VolumeAtlas μ ν)

/-- The relation between the integration charts, the product coordinates,
and the given metric on the source. -/
structure Compatible (D : ProductCharts T A C P.f) (a : Balanced T n₀) : Prop where
  jac : ∀ i, ContinuousOn (T.patch i).jac (T.patch i).chart.source
  forward : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (T.patch i).chart (T.patch i).chart.source
  inverse : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (T.patch i).chart.symm (T.patch i).chart.target
  projects : ∀ i j x, x ∈ (T.patch (D.patch i j)).chart.source →
    ((T.patch (D.patch i j)).chart x).1 = (A.patch i).chart (P.f x)
  first : ∀ i x, x ∈ (T.patch i).chart.source → ∀ j, a.v i x j =
    T.coordVector (fun z => (sourceModel m z).frame j) i x
  second : ∀ i x, x ∈ (T.patch i).chart.source → ∀ j, a.w i x j =
    T.coordVector (fun z => (J₁).J z ((sourceModel m z).frame j)) i x
  smooth : ∀ i j l y, y ∈ (T.patch i).chart.target → ContDiffAt ℝ ∞ (a.D i j l) y
  maps : ∃ idx : Fin T.count → Fin A.count, ∀ i x, x ∈ (T.patch i).chart.source →
    P.f x ∈ (A.patch (idx i)).chart.source

include R hn hd in
/-- The top exterior power and a partition of unity on the product
coordinates yield all source data needed for the integration argument. -/
theorem product_atlas :
    ∃ T : VolumeAtlas (sourceVolume H h (Regular.continuous H h reg)) (b₀).addHaar,
      ∃ (D : ProductCharts T A C P.f) (a : Balanced T n₀), Compatible H g₁ g₂ h T D a := by
  let cont := Regular.continuous H h reg
  let G := sourceMetric H h cont
  have e : sourceVolume H h cont = G.volume b₀ n₀ := G.volume_basis _ _ _
  rw [e]
  let L := fun i j => G.chartInverseDensity b₀ n₀ (R.c i j) (R.forward i j) (R.inverse i j)
  let U := R.totalAtlas L
  have cf := (R.volumeCover L).inBasisAll_forward b₀
  have ci := (R.volumeCover L).inBasisAll_inverse b₀
  have jac (i : Fin U.count) : ContinuousOn (U.patch i).jac (U.patch i).chart.source := by
    let t := (R.patchEquiv L).symm i
    exact (L t.1 t.2).regular.congr (fun x hx => Set.indicator_of_mem hx _)
  let a : Balanced U n₀ := {
    D := fun i => column H h b₀ (U.patch i).chart
    v := fun i x j => U.coordVector (fun z => (sourceModel m z).frame j) i x
    w := fun i x j => U.coordVector (fun z => (J₁).J z ((sourceModel m z).frame j)) i x
    smooth := fun i => column_smooth H g₁ h b₀ (U.patch i).chart (cf i) (ci i) reg
    closed := fun i j y hy => column_closed H g₁ h b₀ (U.patch i).chart (cf i) (ci i) hn hd y hy j
    inverse := by
      intro i x hx M
      have he : (U.patch i).jac x = (density H h b₀ (U.patch i).chart x)⁻¹ := by
        let t := (R.patchEquiv L).symm i
        exact Set.indicator_of_mem hx (L t.1 t.2).J
      rw [he]
      exact column_inverse H g₁ h b₀ (U.patch i).chart (cf i) (ci i) x hx M }
  refine ⟨U,R.productCharts L,a,jac,cf,ci,?_,fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl,?_,fun i => ((R.patchEquiv L).symm i).1,?_⟩
  · intro i j x
    change x ∈ ((R.totalAtlas L).patch _).chart.source →
      (((R.totalAtlas L).patch _).chart x).1 = _
    rw [R.product_chart L i j]
    exact R.projects i j x
  · exact fun i => column_smooth_all H g₁ h b₀ (U.patch i).chart (cf i) (ci i) reg
  · exact fun i x hx => R.maps _ ((R.patchEquiv L).symm i).2 x hx

end SourcePower
end
end NonlinearBKNMorphism.Graphs
