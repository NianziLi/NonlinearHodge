import NonlinearBKNMorphism.Analysis.ChernLu.CurveCoordinateNorm
import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveDegreeFormula
import Batteries.Tactic.OpenPrivate

/-!
# Canonical divisors and the curve atlas integral

The logarithm of the norm of a differential is a scalar function on
the curve. In a chart it is the logarithm of a holomorphic norm minus
the logarithm of the conformal metric. Removing the logarithmic zeros
leaves the negative Laplacian of the metric as the smooth density.
-/

noncomputable section

open Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

open Bochner Subfibrations
open private finitePartition from NonlinearBKNMorphism.Geometry.HodgeVariation.HiggsHamiltonianDescent

universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ,ℂ) 1 X]
    (Ω : Subfibrations.TwoForm ℂ X) (hΩ : Hermitian (baseComplex ℂ X) Ω)

local notation "c" => chartAt ℂ
local notation "N" => coordinateNorm Ω hΩ

def logQuotient (a : X → ℂ) (x : X) :=
  Real.log (‖a x‖ ^ 2 / N x (c x x))

theorem logQuotient_local (a : X → ℂ) (i : X) {z : ℂ} (hz : z ∈ (c i).target) :
    let y := (c i).symm z
    logQuotient Ω hΩ a y =
      Real.log (‖deriv (c y ∘ (c i).symm) z * a y‖ ^ 2 / N i z) := by
  intro y
  have he := coordinateNorm_change Ω hΩ i y y ((c i).map_target hz) (mem_chart_source _ _)
  rw [show c i y = z from (c i).right_inv hz] at he
  have hp := coordinateNorm_pos Ω hΩ i hz
  have hn : ‖deriv (c y ∘ (c i).symm) z‖ ^ 2 ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact hp.ne' he
  rw [logQuotient,norm_mul,mul_pow,he,mul_div_mul_left _ _ hn]

private theorem splitLog (m : ℕ) (a b : ℂ) (d : ℝ) (ha : a ≠ 0 ∨ (m : ℤ) = 0)
    (hb : b ≠ 0) (hd : 0 < d) :
    Real.log (‖a ^ m * b‖ ^ 2 / d) =
      (Real.log (‖b‖ ^ 2) + (-1) * Real.log d) + ((m : ℤ) : ℝ) * Real.log (‖a‖ ^ 2) := by
  have hp : a^m ≠ 0 := by
    rcases ha with h|h
    · exact pow_ne_zero _ h
    · rw [show m = 0 by exact_mod_cast h,pow_zero]
      exact one_ne_zero
  rw [Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr (mul_ne_zero hp hb))) hd.ne',
    norm_mul,mul_pow,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hp))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hb)),norm_pow,← pow_mul,mul_comm m, pow_mul,
    Real.log_pow]
  push_cast
  ring

variable [T2Space X] [CompactSpace X]

theorem canonical_integral (h : ComplexAtlas X)
    (a : X → ℂ) (Z : Finset X) (n : X → ℕ) (hn : ∀ x, n x ≠ 0 → x ∈ Z)
    (hf : ∀ x, ∃ F : ℂ → ℂ, AnalyticAt ℂ F (c x x) ∧ F (c x x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (c x x), let y := (c x).symm z; deriv (c y ∘ (c x).symm) z * a y = (z - c x x) ^ n x * F z) :
    ∃ (A : Type u) (U : AtlasPartition (charts h) A) (D : X → ℂ → ℂ), Density h D ∧
      (∀ x, D x (c x x) = -lap (fun z => Real.log (N x z)) (c x x)) ∧
      (atlasIntegral U D).re = -Real.pi * ((∑ x ∈ Z, n x : ℕ) : ℝ) := by
  obtain ⟨⟨s,U⟩⟩ := finitePartition (charts h)
  choose F hF h₀ he using hf
  let ψ (x : X) (z : ℂ) := Real.log (‖F x z‖ ^ 2) + (-1) * Real.log (N x z)
  have hF' (x : X) : ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ (fun t => Real.log (‖F x t‖^2)) z := by
    filter_upwards [(hF x).eventually_analyticAt,(hF x).continuousAt.eventually_ne (h₀ x)]
      with z hz hne
    exact ((hz.contDiffAt.restrict_scalars ℝ).norm_sq ℂ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  have hN (x : X) : ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ (fun t => Real.log (N x t)) z := by
    filter_upwards [(c x).open_target.eventually_mem ((c x).map_source (mem_chart_source _ _))]
      with z hz
    exact (coordinateNorm_smooth Ω hΩ x hz).log (coordinateNorm_pos Ω hΩ x hz).ne'
  have hs (x : X) : ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ (ψ x) z := by
    filter_upwards [hF' x,hN x] with z hf' hn'
    exact hf'.add (contDiffAt_const.mul hn')
  have hx (x : X) : ∀ᶠ z in 𝓝 (c x x), z ≠ c x x ∨ (n x : ℤ) = 0 →
      logQuotient Ω hΩ a ((c x).symm z) = ψ x z + ((n x : ℤ) : ℝ) * Real.log (‖z - c x x‖ ^ 2) := by
    filter_upwards [(c x).open_target.eventually_mem ((c x).map_source (mem_chart_source _ _)),
      he x,(hF x).continuousAt.eventually_ne (h₀ x)] with z hz h₁ h₂
    intro ha
    rw [logQuotient_local Ω hΩ a x hz]
    dsimp only at h₁ ⊢
    rw [h₁]
    exact splitLog _ _ _ _ (ha.imp_left sub_ne_zero.mpr) h₂ (coordinateNorm_pos Ω hΩ x hz)
  obtain ⟨D,hD,hval,hint⟩ := degree_formula h U Z (n := fun x => n x)
    (fun x h' => hn x (by exact_mod_cast h')) (logQuotient Ω hΩ a) ψ hs hx
  refine ⟨_,U,D,hD,fun x => ?_,?_⟩
  · rw [hval]
    dsimp only [ψ]
    rw [lap_add (hF' x) ((hN x).mono fun _ ht => contDiffAt_const.mul ht),
      lap_log_norm_sq_of_analyticAt (hF x) (h₀ x),lap_const_mul _ (hN x)]
    simp
  · rw [hint]
    simp

end NonlinearBKNMorphism.ChernLu.Normal.Curve
