import NonlinearBKNMorphism.Examples.Subfibrations.HiggsCurveAtlas
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Geometric degree and the two curvature averages for the split example

The curvatures in a unit complex direction are π times the traces of
the first Chern forms. Their sum and difference are the source terms
in the determinant and ratio equations, respectively.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers

open Bochner MetricTensor Coupling.Global MeasureTheory Arrow
open scoped Topology ContDiff Manifold

variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] {E : Bundle S ι} (c : E.Centers) (h : E.Split)
    {k : Fin 2} {a b : ι → ℂ → ℂ} (ha : LineMetric E k a)
    (Ω : Subfibrations.TwoForm ℂ S) (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)

local instance curveReal : IsManifold 𝓘(ℝ,ℂ) ∞ S := Graphs.realBaseSmooth ℂ S
local notation "fr" => unitaryFrame Ω hΩ
local notation "L" => c.line h ha

def curvatureCoefficient (s : S) : ℝ :=
  Real.pi * contraction (fr s) (fun v w => val (L).c₁ s ![v,w])

theorem continuous_curvature : Continuous (c.curvatureCoefficient h ha Ω hΩ) :=
  continuous_const.mul (continuous_two_trace Ω hΩ (L).smooth_c₁)

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
local notation "vol" => wedgeVolume Ω hΩ

/-- The integral of c₁(L) on the curve. -/
def degree : ℝ := twoDegree Ω hΩ (L).c₁

theorem curvature_integral :
    (∫ s, c.curvatureCoefficient h ha Ω hΩ s ∂vol) = Real.pi * c.degree h ha Ω hΩ := by
  rw [degree,twoDegree_eq_integral Ω hΩ (by simp),wedgeVolume_eq_metric]
  simp only [curvatureCoefficient,integral_const_mul,Module.finrank_self,Nat.cast_one,div_one]

variable [CompactSpace S]

theorem integrable_curvature : Integrable (c.curvatureCoefficient h ha Ω hΩ) vol := by
  rw [wedgeVolume_eq_metric]
  have := (baseMetric Ω hΩ).locallyFinite (Module.finBasis ℝ ℂ) (Module.finrank ℂ ℂ)
  exact (c.continuous_curvature h ha Ω hΩ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Changing the reference metric changes c₁ by the differential of
a global one-form. No separate closedness assumption is needed on a curve. -/
theorem degree_independent [T2Space S] (hb : LineMetric E k b) :
    c.degree h ha Ω hΩ = c.degree h hb Ω hΩ := by
  have hd : ClosedPowerOn Ω (Module.finrank ℂ ℂ - 1) := by
    rw [Module.finrank_self]
    exact closedPowerOn_zero Ω
  exact twoDegree_eq_of_exact_sub Ω hΩ (by simp) hd (L).smooth_c₁
    (c.line h hb).smooth_c₁ ((L).c₁_metric_exact _ rfl rfl)

variable (a₀ : LineMetric E 0 a) (b₀ : LineMetric E 1 b)

local notation "d₁" => c.degree h a₀ Ω hΩ
local notation "d₂" => c.degree h b₀ Ω hΩ
local notation "K₁" => c.curvatureCoefficient h a₀ Ω hΩ
local notation "K₂" => c.curvatureCoefficient h b₀ Ω hΩ

theorem integral_sum :
    (∫ s, K₁ s + K₂ s ∂vol) = Real.pi * (d₁ + d₂) := by
  rw [integral_add (c.integrable_curvature h a₀ Ω hΩ) (c.integrable_curvature h b₀ Ω hΩ),
    curvature_integral,curvature_integral,mul_add]

theorem integral_difference :
    (∫ s, K₁ s - K₂ s ∂vol) = Real.pi * (d₁ - d₂) := by
  rw [integral_sub (c.integrable_curvature h a₀ Ω hΩ) (c.integrable_curvature h b₀ Ω hΩ),
    curvature_integral,curvature_integral,mul_sub]

/-- The exact source term conditions for the determinant and ratio
equations in degree zero. -/
theorem curvature_averages_iff :
    ((∫ s, K₁ s + K₂ s ∂vol) = 0 ∧ (∫ s, K₁ s - K₂ s ∂vol) < 0) ↔
      d₁ + d₂ = 0 ∧ d₁ < d₂ := by
  rw [integral_sum,integral_difference,mul_eq_zero,or_iff_right Real.pi_pos.ne',
    mul_sub, sub_neg, mul_lt_mul_iff_right₀ Real.pi_pos]

omit [CompactSpace S] in
/-- The only invariant holomorphic line is the first axis. This
computes its strict slope inequality using actual real Chern degrees. -/
theorem invariant_slope [PreconnectedSpace S] (u : E.Arrow) (hu : u.Nonzero)
    (hd : d₁ < d₂) (F : Family S ι) (hf : E.Line F) (hi : E.Invariant u.θ F) :
    F = E.first ∧ 2 * d₁ < d₁ + d₂ :=
  ⟨u.unique_line h hu hf hi,by linarith⟩

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers
