import NonlinearBKNMorphism.Geometry.Coupling.SymplecticPowers
import NonlinearBKNMorphism.Geometry.Coupling.SymplecticDensity
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

/-!
# Fiber integration with the symplectic volume in a real atlas

The positive chart density is the absolute value of the vertical top
exterior power. Ratios therefore integrate the two lifted exterior forms
with their signs determined by the symplectic orientation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global.SymplecticSlice

open Bochner MetricTensor Graphs.Hamiltonian MeasureTheory
open scoped Manifold ContDiff

variable {B V X S Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm (B × V) X}
    (F : SymplecticSlice V Y f s W) (Ω : Subfibrations.TwoForm (B × V) X)
    (L : X → B →L[ℝ] (B × V))

local notation "E" => B × V

local notation "m" => Module.finrank ℝ V / 2

def volumeBasis (y : Y) : Module.Basis (Fin (2*m)) ℝ V :=
  Module.finBasisOfFinrankEq ℝ V (real_even_dim (F.J y) (F.square y)).symm

def topVectors (y : Y) : Fin (2*m) → V :=
  chartInverse (chartAt V y) y ∘ F.volumeBasis y

omit [FiniteDimensional ℝ B] [TopologicalSpace S] [ChartedSpace B S] in
theorem exterior_density (c : OpenPartialHomeomorph Y V)
    (b : Module.Basis (Fin (2*m)) ℝ V) (y : Y) :
    |exteriorPower m (val F.omega y) (chartInverse c y ∘ b)| =
      F.metric.chartDensity b m c y := by
  have h := real_power_density (F.J y) (F.metric.form y) (val F.omega y) (F.square y)
    (F.metric.pos y) (F.metric.symm y) (F.compatible y) (chartInverse c y ∘ b)
  have he : Matrix.of (fun i j =>
        F.metric.form y ((chartInverse c y ∘ b) i) ((chartInverse c y ∘ b) j)) =
      LinearMap.BilinForm.toMatrix b (F.metric.chartGram c y) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [he] at h
  exact h

omit [FiniteDimensional ℝ B] [TopologicalSpace S] [ChartedSpace B S] in
theorem top_ne (y : Y) : exteriorPower m (val F.omega y) (F.topVectors y) ≠ 0 := by
  apply abs_pos.mp
  rw [topVectors, F.exterior_density]
  exact F.metric.chartDensity_pos _ _ _ contMDiffOn_chart contMDiffOn_chart_symm _ (mem_chart_source _ _)

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

/-- Integral of the horizontal block wedged with the vertical power. -/
def mixedPush (u v : B) : ℝ := ∫ y, F.mixedRatio Ω L u v y (F.topVectors y) ∂F.measure

/-- Integral of the next exterior power of the total form. -/
def powerPush (u v : B) : ℝ := ∫ y, F.powerRatio Ω L u v y (F.topVectors y) ∂F.measure

variable (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (he : ∀ x a b, D (B × V) B f x a = 0 → D (B × V) B f x b = 0 →
      val Ω x ![a,b] = val W x ![a,b])
    (hr : ∀ x u, D (B × V) B f x (L x u) = u)
    (ho : ∀ x u z, D (B × V) B f x z = 0 → val Ω x ![L x u,z] = 0)

include hf he hr in
theorem mixedPush_eq (u v : B) :
    F.mixedPush Ω L u v = ∫ y, F.blockValue Ω L u v y ∂F.measure :=
  integral_congr_ae (Filter.Eventually.of_forall fun y =>
    F.mixedRatio_eq Ω L hf he hr u v y _ (F.top_ne y))

include hf he hr ho in
theorem powerPush_eq (u v : B) :
    F.powerPush Ω L u v = (((m : ℕ) : ℝ) + 1) * F.mixedPush Ω L u v := by
  rw [F.mixedPush_eq Ω L hf he hr, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    F.powerRatio_eq Ω L hf he hr ho (real_even_dim (F.J y) (F.square y))
      u v y _ (F.top_ne y))

end NonlinearBKNMorphism.Coupling.Global.SymplecticSlice
