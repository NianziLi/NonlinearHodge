import NonlinearBKNMorphism.Examples.Subfibrations.HiggsGlobalPoisson
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsWeighted

/-!
# The normalized weighted mean and the linear source correction

The measure is the geometric area of the curve. The weight may have
zeros. Its total mass is strictly positive and fixes the constant in
the nonlinear equation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian Bochner MetricTensor Coupling.Global
open MeasureTheory Arrow
open scoped Topology Manifold ContDiff ContinuousMap

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    {Q : ι → ℂ → ℝ}

theorem SmoothFunction.continuous {f : S → ℝ} (hf : E.SmoothFunction f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i,hi⟩ := E.cover x
  refine ((hf _ _ ((E.e i).map_source hi)).continuousAt.comp
    ((E.e i).continuousAt hi)).congr_of_eventuallyEq ?_
  filter_upwards [(E.e i).open_source.mem_nhds hi] with y hy
  simp only [Function.comp_apply,(E.e i).left_inv hy]

section Mean

variable [CompactSpace S] [MeasurableSpace S] {μ : Measure S} {q : S → ℝ}

private theorem normalized_mean (hi : ∀ f : C(S,ℝ), Integrable (fun x => q x * f x) μ)
    (hn : 0 ≤ q) (hp : 0 < ∫ x, q x ∂μ) :
    ∃ L : C(S,ℝ) →ₗ[ℝ] ℝ, Continuous L ∧ L 1 = 1 ∧
      ∀ f, L f = (∫ x, q x * f x ∂μ) / (∫ x, q x ∂μ) := by
  let L : C(S,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (∫ x, q x * f x ∂μ) / (∫ x, q x ∂μ)
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply,mul_add,integral_add (hi f) (hi g),add_div]
      map_smul' := fun r f => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
        simp_rw [mul_left_comm (q _) r]
        rw [integral_const_mul,mul_div_assoc] }
  have hl : L 1 = 1 := by
    change (∫ x, q x * 1 ∂μ) / _ = 1
    simp only [mul_one,div_self hp.ne']
  have hmono : Monotone L := by
    intro f g h
    exact div_le_div_of_nonneg_right (integral_mono (hi f) (hi g)
      (fun x => mul_le_mul_of_nonneg_left (h x) (hn x))) hp.le
  have hcont : Continuous L := by
    refine (L.mkContinuous 1 ?_).continuous
    intro f
    rw [one_mul,Real.norm_eq_abs,abs_le]
    have hm : (-‖f‖) • (1 : C(S,ℝ)) ≤ f ∧ f ≤ ‖f‖ • (1 : C(S,ℝ)) := by
      constructor
      · intro x
        change -‖f‖ * 1 ≤ f x
        rw [mul_one]
        exact (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm x))).1
      · intro x
        change f x ≤ ‖f‖ * 1
        rw [mul_one]
        exact (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm x))).2
    simpa only [map_smul,hl,smul_eq_mul,mul_one] using And.intro (hmono hm.1) (hmono hm.2)
  exact ⟨L,hcont,hl,fun _ => rfl⟩

end Mean

namespace Centers

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (c : E.Centers) (Ω : Subfibrations.TwoForm ℂ S)
    (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)
    (h : E.Split) {a : ι → ℂ → ℂ} {k : Fin 2} (ha : LineMetric E k a)

local instance meanReal : IsManifold 𝓘(ℝ,ℂ) ∞ S := Graphs.realBaseSmooth ℂ S
local notation "vol" => wedgeVolume Ω hΩ
local notation "d" => c.degree h ha Ω hΩ
local notation "q" => c.normalize Ω Q

omit [ConnectedSpace S] in
private theorem integrable_continuous {g : S → ℝ} (hg : Continuous g) : Integrable g vol := by
  rw [wedgeVolume_eq_metric]
  have := (baseMetric Ω hΩ).locallyFinite (Module.finBasis ℝ ℂ) (Module.finrank ℂ ℂ)
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S] in
include hΩ in
theorem normalize_nonneg (hQ : E.PositiveWeight Q) : 0 ≤ q := by
  intro x
  have hx := (E.e (c.idx x)).map_source (c.mem x)
  rw [normalize,c.eq_chart]
  exact div_nonneg (hQ.nonneg _ _ hx) (area_pos Ω hΩ x).le

theorem weight_mass (hd : d ≠ 0) (hQ : E.PositiveWeight Q) : 0 < ∫ x, q x ∂vol := by
  have hc := c.continuous_density Ω hΩ h ha hd hQ.toDensity
  have : (vol).IsOpenPosMeasure := by
    rw [wedgeVolume_eq_metric]
    exact (baseMetric Ω hΩ).openPos _ _
  obtain ⟨i,z,hz,hpos⟩ := hQ.pos
  let x := (E.e i).symm z
  have hx : x ∈ (E.e i).source := (E.e i).map_target hz
  have he := hQ.change i (c.idx x) x hx (c.mem x)
  rw [show E.e i x = z from (E.e i).right_inv hz] at he
  apply integral_pos_of_integrable_nonneg_ne_zero hc (integrable_continuous Ω hΩ hc)
    (c.normalize_nonneg Ω hΩ hQ) (x := x)
  rw [normalize,c.eq_chart]
  exact div_ne_zero (fun h₀ => hpos.ne' (by rw [he,h₀,mul_zero])) (area_pos Ω hΩ x).ne'

theorem weighted_poisson (hd : d ≠ 0) (hQ : E.PositiveWeight Q) :
    ∃ L : C(S,ℝ) →ₗ[ℝ] ℝ, Continuous L ∧ L 1 = 1 ∧
      ∀ f ∈ E.smoothSpace, L f = 0 → ∃ u ∈ E.smoothSpace, L u = 0 ∧ E.WeightedEquation Q u f := by
  have hc := c.continuous_density Ω hΩ h ha hd hQ.toDensity
  have hm := c.weight_mass Ω hΩ h ha hd hQ
  have hi (f : C(S,ℝ)) : Integrable (fun x => q x * f x) vol :=
    integrable_continuous Ω hΩ (hc.mul f.continuous)
  obtain ⟨L,hL,h1,he⟩ := normalized_mean hi (c.normalize_nonneg Ω hΩ hQ) hm
  refine ⟨L,hL,h1,?_⟩
  intro f hf hzero
  have eq : c.normalize Ω (E.weighted Q f) = fun x => q x * f x := by
    funext x
    rw [normalize,normalize,weighted,c.eq_chart,(E.e (c.idx x)).left_inv (c.mem x),div_mul_eq_mul_div]
  have hz : (∫ x, q x * f x ∂vol) = 0 := by
    rw [he,div_eq_zero_iff] at hzero
    exact hzero.resolve_right hm.ne'
  obtain ⟨u,hu,hd'⟩ := c.poisson Ω hΩ h ha hd _ (hQ.toDensity.weighted hf)
    (by rw [eq]; exact hi f) (by rw [eq]; exact hz)
  let v : C(S,ℝ) := ⟨u,hu.continuous⟩
  have hv : E.WeightedEquation Q v f := ⟨hu,hd'⟩
  have hs := hv.sub (WeightedEquation.constant E Q (L v))
  rw [sub_zero] at hs
  exact ⟨_,hs.1,by rw [map_sub,map_smul,h1,smul_eq_mul,mul_one,sub_self],hs⟩

theorem correct_source (hd : d ≠ 0) (hQ : E.PositiveWeight Q) {F : ι → ℂ → ℝ}
    (hF : E.Density F) (hi : Integrable (c.normalize Ω F) vol) (hn : (∫ x, c.normalize Ω F x ∂vol) < 0) :
    ∃ (β : ℝ) (_ : 0 < β) (v : C(S,ℝ)), v ∈ E.smoothSpace ∧
      ∀ i z, z ∈ (E.e i).target → Δ (v ∘ (E.e i).symm) z = 2 * (F i z + β * Q i z) := by
  let β := -(∫ x, c.normalize Ω F x ∂vol) / (∫ x, q x ∂vol)
  have hm := c.weight_mass Ω hΩ h ha hd hQ
  have hβ : 0 < β := div_pos (neg_pos.mpr hn) hm
  have eq : c.normalize Ω (F + β • Q) = fun x => c.normalize Ω F x + β * q x := by
    funext x
    rw [normalize,normalize,normalize]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div,mul_div_assoc]
  have hj := (integrable_continuous Ω hΩ
    (c.continuous_density Ω hΩ h ha hd hQ.toDensity)).const_mul β
  obtain ⟨v,hv,he⟩ := c.poisson Ω hΩ h ha hd _ (hF.add (hQ.toDensity.scale β))
    (by rw [eq]; exact hi.add hj)
    (by rw [eq,integral_add hi hj,integral_const_mul,div_mul_cancel₀ _ hm.ne',add_neg_cancel])
  exact ⟨β,hβ,⟨v,hv.continuous⟩,hv,he⟩

end Centers
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
