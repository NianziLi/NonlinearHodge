import NonlinearBKNMorphism.Analysis.ChernLu.CanonicalDivisor
import NonlinearBKNMorphism.Analysis.ChernLu.CanonicalIntegral
import NonlinearBKNMorphism.Analysis.ChernLu.CurveTangentIntegral

/-!
# Gauss–Bonnet from the period genus

For a compact connected complex curve the period genus determines the
number of zeros of a holomorphic differential. Integrating the logarithm
of its norm computes the degree of the tangent bundle in any Hermitian
metric, without a prescribed triangulation.
-/

noncomputable section
open Filter Topology
open scoped Manifold ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

open Bochner Subfibrations Coupling.Global MeasureTheory

attribute [local instance] realAtlas

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ,ℂ) 1 X]

local notation "c" => chartAt ℂ

theorem complexAtlas_curve (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ,ℂ) 1 X] : ComplexAtlas X := by
  intro i j x hi hj
  have h : ∀ᶠ z in 𝓝 (c i x), DifferentiableAt ℂ (c j ∘ (c i).symm) z := by
    have hs : (c i).symm (c i x) ∈ (c j).source := by rw [(c i).left_inv hi]; exact hj
    have ht := (c i).map_source hi
    filter_upwards [(c i).open_target.eventually_mem ht,
      ((c i).continuousAt_symm ht).eventually ((c j).open_source.eventually_mem hs)] with z hz he
    have h₁ := (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) i).symm.mdifferentiableAt hz
    have h₂ := (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) j).mdifferentiableAt he
    exact (h₂.comp z h₁).differentiableAt
  exact DifferentiableOn.analyticAt (s := {z | DifferentiableAt ℂ (c j ∘ (c i).symm) z})
    (fun _ hz => DifferentiableAt.differentiableWithinAt hz) h

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompactSpace X]
    (Ω : Subfibrations.TwoForm ℂ X) (hΩ : Hermitian (baseComplex ℂ X) Ω)

theorem tangentDegree_of_periods {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) :
    tangentDegree Ω hΩ (by simp) = 2 - 2 * (g : ℝ) := by
  let h := complexAtlas_curve X
  obtain ⟨α,Z,n,_,hn,hd,hf⟩ := canonical_divisor h hg h2
  have he (x : X) : ∃ F : ℂ → ℂ, AnalyticAt ℂ F (c x x) ∧ F (c x x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (c x x), let y := (c x).symm z; deriv (c y ∘ (c x).symm) z * α.val y =
        (z - c x x) ^ n x * F z := by
    obtain ⟨F,hF,h₀,hx⟩ := hf x
    refine ⟨F,hF,h₀,?_⟩
    filter_upwards [hx,(c x).open_target.eventually_mem ((c x).map_source (mem_chart_source _ _))]
      with z hz hs
    rw [← hz]
    simp only [CurveTensor.coeff,CurveTensor.change,CurveTensor.jac,zpow_zero,zpow_one,mul_one,
      (c x).right_inv hs]
  obtain ⟨A,U,D,hD,hval,hint⟩ := canonical_integral Ω hΩ h α.val Z n hn he
  have hv := atlasIntegral_tangentDegree Ω hΩ h U hD hval
  rw [hint,neg_mul,← mul_neg] at hv
  have hr : (∑ x ∈ Z, n x : ℕ) + 2 = 2 * g := hd
  have hc : ((∑ x ∈ Z, n x : ℕ) : ℝ) + 2 = 2 * g := by exact_mod_cast hr
  rw [← mul_left_cancel₀ Real.pi_ne_zero hv]
  linarith

theorem area_of_periods {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g)
    (hK : ∀ s, gaussian Ω hΩ s = -1) :
    (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (g - 1) :=
  area_of_degree Ω hΩ (by simp) hK (tangentDegree_of_periods Ω hΩ hg h2)

end NonlinearBKNMorphism.ChernLu.Normal.Curve
