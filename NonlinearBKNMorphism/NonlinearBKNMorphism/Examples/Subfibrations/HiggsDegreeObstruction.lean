import NonlinearBKNMorphism.Examples.Subfibrations.HiggsCurveCurvature
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsScalarCriterion

/-!
# The degree obstruction to the harmonic metric in Example 4.22

For a nonzero arrow the ratio curvature has strictly negative integral.
This proves necessity of the two degree conditions directly from the
Hitchin equations and does not require a stability correspondence.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
open Complex Bochner MetricTensor Coupling.Global MeasureTheory Arrow
open scoped Topology ContDiff Manifold ComplexConjugate

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι} (u : E.Arrow)
    {a b : ι → ℂ → ℂ}

def Arrow.weight (a b : ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℝ :=
  normSq (u.φ i z) * (a i z).re / (b i z).re

theorem Arrow.weight_coeff (ha : LineMetric E 0 a) (hb : LineMetric E 1 b)
    {i : ι} {z : ℂ} (hz : z ∈ (E.e i).target) :
    (u.weight a b i z : ℂ) = u.φ i z * u.adj (orthogonalSum a b) i z := by
  change (↑(normSq _ * (a i z).re / (b i z).re) : ℂ) =
    u.φ i z * ((b i z)⁻¹ * (conj (u.φ i z) * a i z))
  rw [Complex.ofReal_div,Complex.ofReal_mul,← Complex.mul_conj,
    Centers.real_of_fixed (ha.real _ _ hz), Centers.real_of_fixed (hb.real _ _ hz)]
  ring

namespace Centers

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    (c : E.Centers) (h : E.Split)
    (Ω : Subfibrations.TwoForm ℂ S) (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)

def potential (a b : ι → ℂ → ℂ) (s : S) : ℝ :=
  u.weight a b (c.idx s) (chartAt ℂ s s) / val Ω s ![1,I]

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] in
include hΩ in
theorem potential_nonneg (ha : LineMetric E 0 a) (hb : LineMetric E 1 b) :
    0 ≤ c.potential u Ω a b := by
  intro s
  have hz : chartAt ℂ s s ∈ (E.e (c.idx s)).target := by
    rw [← c.eq_chart]
    exact (chartAt ℂ s).map_source (mem_chart_source _ _)
  exact div_nonneg (div_nonneg (mul_nonneg (normSq_nonneg _) (ha.positive _ _ hz).le)
    (hb.positive _ _ hz).le) (area_pos Ω hΩ s).le

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] in
include h hΩ in
theorem potential_positive (hu : u.Nonzero) (ha : LineMetric E 0 a) (hb : LineMetric E 1 b) :
    ∃ s, 0 < c.potential u Ω a b s := by
  obtain ⟨i,s,hi,hs⟩ := hu
  have hn : u.φ (c.idx s) (E.e (c.idx s) s) ≠ 0 := by
    intro hz
    exact hs ((u.zero_iff h hi).mp ((u.zero_iff h (c.mem s)).mpr hz))
  have hz := (E.e (c.idx s)).map_source (c.mem s)
  refine ⟨s,?_⟩
  rw [potential,c.eq_chart]
  exact div_pos (div_pos (mul_pos (normSq_pos.mpr hn) (ha.positive _ _ hz))
    (hb.positive _ _ hz)) (area_pos Ω hΩ s)

theorem normalized_equations (hs : u.ScalarSolution a b) (s : S) :
    c.curvatureCoefficient h hs.first Ω hΩ s = -c.potential u Ω a b s ∧
    c.curvatureCoefficient h hs.second Ω hΩ s = c.potential u Ω a b s := by
  have hz : chartAt ℂ s s ∈ (E.e (c.idx s)).target := by
    rw [← c.eq_chart]
    exact (chartAt ℂ s).map_source (mem_chart_source _ _)
  obtain ⟨e,f⟩ := hs.equations _ _ hz
  rw [mul_comm (u.adj _ _ _)] at f
  rw [normalized_curvature,normalized_curvature,eq_neg_of_add_eq_zero_left e,
    sub_eq_zero.mp f,← u.weight_coeff hs.first hs.second hz,neg_re,ofReal_re,neg_div]
  exact ⟨rfl,rfl⟩

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [CompactSpace S]
local instance obstructionReal : IsManifold 𝓘(ℝ,ℂ) ∞ S := Graphs.realBaseSmooth ℂ S
local notation "vol" => wedgeVolume Ω hΩ

theorem scalar_degrees (hu : u.Nonzero) (hs : u.ScalarSolution a b) :
    c.degree h hs.first Ω hΩ + c.degree h hs.second Ω hΩ = 0 ∧
      c.degree h hs.first Ω hΩ < c.degree h hs.second Ω hΩ := by
  have hf : c.potential u Ω a b = c.curvatureCoefficient h hs.second Ω hΩ :=
    funext fun s => (c.normalized_equations u h Ω hΩ hs s).2.symm
  have hq : 0 < ∫ x, c.potential u Ω a b x ∂vol := by
    have : (vol).IsOpenPosMeasure := by
      rw [wedgeVolume_eq_metric]
      exact (baseMetric Ω hΩ).openPos _ _
    obtain ⟨x,hx⟩ := c.potential_positive u h Ω hΩ hu hs.first hs.second
    exact integral_pos_of_integrable_nonneg_ne_zero
      (hf.symm ▸ c.continuous_curvature h hs.second Ω hΩ)
      (hf.symm ▸ c.integrable_curvature h hs.second Ω hΩ)
      (c.potential_nonneg u Ω hΩ hs.first hs.second) hx.ne'
  have hn : c.curvatureCoefficient h hs.first Ω hΩ = fun x => -c.potential u Ω a b x :=
    funext fun s => (c.normalized_equations u h Ω hΩ hs s).1
  have e := c.curvature_integral h hs.first Ω hΩ
  have f := c.curvature_integral h hs.second Ω hΩ
  rw [hn,integral_neg] at e
  rw [← hf] at f
  constructor
  · apply (mul_right_injective₀ Real.pi_pos.ne')
    dsimp only
    rw [mul_add,← e,← f,neg_add_cancel,mul_zero]
  · apply (mul_lt_mul_iff_right₀ Real.pi_pos).mp
    rw [← e,← f]
    linarith

theorem necessary_degrees [T2Space S] [ConnectedSpace S] (hu : u.Nonzero)
    (ha : LineMetric E 0 a) (hb : LineMetric E 1 b) {H : Field ι} (hh : E.Harmonic u.θ H) :
    c.degree h ha Ω hΩ + c.degree h hb Ω hΩ = 0 ∧ c.degree h ha Ω hΩ < c.degree h hb Ω hΩ := by
  have hs := u.scalar_of_harmonic h hu hh
  rw [c.degree_independent h ha Ω hΩ hs.first,c.degree_independent h hb Ω hΩ hs.second]
  exact c.scalar_degrees u h Ω hΩ hu hs

end Centers
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
