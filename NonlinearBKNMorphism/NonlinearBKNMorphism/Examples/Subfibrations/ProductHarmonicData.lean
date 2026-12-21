import NonlinearBKNMorphism.Examples.Subfibrations.ChartGeometry

/-!
# Harmonic charts of the trivial family

Each fiber admits a full family of geometric charts with zero
coefficients. Each center uses its own open base disk.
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


variable [Nontrivial E] {O : Opens ℂ}
    {ΩY : Subfibrations.TwoForm E Y}
    (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (hc : Subfibrations.ClosedTwo ΩY)

local notation "θ₀" => productAlmostHiggs S Y E
local notation "g₀" => productFiberMetric S hY hc
local notation "m₀" => trivialComoment S Y E

local instance diskComplete : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

private theorem coefficients_zero (x : S × Y)
    (d : GeometricData g₀ R θ₀ 0 m₀ x (diskBox E O) Y)
    (h₁ : d.Γ = 0) (h₂ : d.R = 0) (i : Y) :
    d.data.coefficients i = (⟨0,0,0⟩ : Products.Coefficients ℂ E) := by
  let T := Y → functions (diskBox E O)
  have hd : d.data.Γ = 0 := h₁
  have hs : d.data.source = 0 := h₂
  have hlin : linearPart (0 : ℂ →ₗ[ℝ] T) = 0 := by
    apply LinearMap.ext
    intro b
    change 0 - Complex.I • (0 : T) = 0
    rw [smul_zero, sub_zero]
  have hanti : antiPart (0 : ℂ →ₗ[ℝ] T) = 0 := by
    apply LinearMap.ext
    intro b
    change 0 + Complex.I • (0 : T) = 0
    rw [smul_zero, add_zero]
  have hn : (0 : ℂ →ₗ⋆[ℂ] T) + -0 = 0 := by
    apply LinearMap.ext
    intro b
    exact add_neg_cancel (0 : T)
  simp only [CoefficientData.coefficients,hd,hs,plusPart,minusPart,hlin,hanti,
    smul_zero,hn,add_zero]
  congr 1
  funext p t
  cases p <;> rfl

/-- On an individual fiber, the geometric charts can always be taken
on the preferred base chart translated to its center. -/
theorem productHarmonicFiber (x : S × Y) :
    ∃ d : GeometricData g₀ R θ₀ 0 m₀ x (diskBox E (localDisk x.1)) Y,
      (∀ i, (d.data.coefficients i).Harmonic) ∧
      d.data.presentation.Flat ∧ d.data.presentation.Higgs := by
  obtain ⟨d,h₁,h₂⟩ := productGeometricData hY hc x
    (O := localDisk x.1) (baseDisk_mem x.1) Set.Subset.rfl
  have h (i : Y) : (d.data.coefficients i).Harmonic := by
    rw [coefficients_zero hY hc x d h₁ h₂ i,← trivial_charts (E := E) x.1 i]
    exact product_harmonic x.1 i
  exact ⟨d,h,d.data.of_tensors (fun i t _ a b => h i t.1 t.2 a b)⟩

/-- Use the translated chart at each base point and the zero comoment. -/
def productHarmonicCharts :
    HarmonicCharts g₀ R θ₀ 0 (fun x => diskBox E (localDisk x.1)) (fun _ => Y) := by
  choose d h₁ h₂ using fun x : S × Y =>
    productGeometricData hY hc x (O := localDisk x.1) (baseDisk_mem x.1) Set.Subset.rfl
  refine {
    moment := m₀
    charts := d
    tensors := ?_
    vertical := product_relativeLaw S hY hc
    parallel := trivial_parallel
    preserves := product_preserves S hY hc }
  intro x i t _ a b
  rw [coefficients_zero hY hc x (d x) (h₁ x) (h₂ x) i,
    ← trivial_charts (E := E) x.1 i]
  exact product_harmonic x.1 i t.1 t.2 a b

end NonlinearBKNMorphism.Subexamples.MultiSection
