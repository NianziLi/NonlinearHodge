import NonlinearBKNMorphism.Geometry.Correspondence.AverageSeparation
import NonlinearBKNMorphism.Geometry.Correspondence.ExactSubmodule

/-! # Recovering smooth scalar approximants from a compact vector family -/

noncomputable section
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.ProjectiveMonodromy
open Vanishing.Scalar Coupling.Global Bochner
universe u
attribute [local instance] covectorReal covectorTower covectorManifold
  covectorMeasurable covectorBorel covectorSpace covectorBorelSpace

variable {Y : ComplexManifold.{u}}
local notation "E" => Y.model
local notation "X" => Y.carrier

local notation "R" => 𝓘(ℝ,E)
local notation "τ" => Module.Basis.addHaar (realReference E)
local instance familyRealDim : FiniteDimensional ℝ Y.model :=
  FiniteDimensional.trans ℝ ℂ Y.model

variable {α : Y.carrier → Y.model →L[ℝ] ℂ}

variable {ι : Type*} (p : ι → Y.carrier) (A : ι → Set Y.model)
    (ha : ∀ i, A i ⊆ (chartAt Y.model (p i)).target)
    [∀ i, CompactSpace (A i)]

theorem smooth_approximation (G : ι → ℂ → E → E →L[ℝ] ℂ)
    (hd : ∀ i t, ∀ x ∈ A i, ContDiffAt ℝ 1 (Function.uncurry (G i)) (t,x))
    (h₀ : ∀ i, G i 0 = inParameter α (chartAt E (p i)).symm)
    (h : ∃ u : ℕ → (∀ i, C(↥(A i), E →L[ℝ] ℂ)),
      (∀ n, u n ∈ exactSubmodule (Y := Y) p A ha) ∧
      ∀ i, Tendsto (fun n => ChartSeparation.patchNorm τ (A i) (u n i - compactVector A G hd 0 i))
        atTop (𝓝 0)) :
    ∃ f : ℕ → X → ℂ, (∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (f n)) ∧
      ∀ i, Tendsto (fun n => ∫ z in A i,
        ‖barPart (fderiv ℝ (f n ∘ (chartAt E (p i)).symm) z) -
          inParameter α (chartAt E (p i)).symm z‖ ∂τ) atTop (𝓝 0) := by
  obtain ⟨u,hu,hu'⟩ := h
  choose f hf heq using fun n => (mem_exactSubmodule_iff (Y := Y) p A ha (u n)).mp (hu n)
  refine ⟨f,hf,fun i => Tendsto.congr (fun n => ?_) (hu' i)⟩
  refine ChartSeparation.patchNorm_sub_eq τ (A i) (isCompact_iff_compactSpace.mpr inferInstance)
    _ _ _ _ (heq n i) ?_
  intro x
  rw [compactVector_apply,h₀]

end NonlinearBKNMorphism.ProjectiveMonodromy
