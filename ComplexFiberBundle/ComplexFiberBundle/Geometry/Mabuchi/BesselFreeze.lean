import ComplexFiberBundle.Geometry.Mabuchi.BesselSmallExtension
import ComplexFiberBundle.Geometry.Mabuchi.BesselWeakIntegration
import ComplexFiberBundle.Geometry.Mabuchi.BesselCutoffExpansion

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E ι I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

local notation "Idx" => ι × ι × ι × ι

variable [DecidableEq ι] (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
  {U : Set E} (hU : IsOpen U) {x₀ : E} (hx : x₀ ∈ U)
  {P R : ι → ι → E → ℝ} {Q S : ι → E → ℝ}
  (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) U)
  (hQ : ∀ i, ContDiffOn ℝ ∞ (Q i) U)
  (hR : ∀ i j, ContDiffOn ℝ ∞ (R i j) U)
  (hS : ∀ i, ContDiffOn ℝ ∞ (S i) U)
  (h0 : ∀ i j, P i j x₀ = if i = j then 1 else 0)
  {u : E → ℝ} (hu : MemLp u 2 μ)
  (he : ∀ f, TestOn U f → (∫ x in U, u x * fourth b P Q R S f x ∂μ) = 0)

include hU hx hP hQ hR hS h0 hu he

/-- Freeze the principal part at its normalized value at the center. The
same neighborhood and the same uniformly small coefficients work for all
cutoffs, without differentiating the square-integrable unknown. -/
theorem freeze :
    ∃ (V : Set E) (d : Idx → E → ℝ) (w : Idx → List ι) (δ : ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ (∀ χ, TestOn V χ → MemLp (u * χ) 2 μ) ∧
      0 ≤ δ ∧ (Fintype.card Idx : ℝ) * δ < 1 ∧ (∀ i, Test (d i)) ∧
      (∀ i x, |d i x| ≤ δ) ∧ (∀ i, (w i).length ≤ 4) ∧ LocalEquation b μ V u d w := by
  let c := fun (t : Idx) x =>
    (if t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2 then (1:ℝ) else 0) -
      P t.1 t.2.1 x * P t.2.2.1 t.2.2.2 x
  let w := fun (t : Idx) => [t.2.1,t.1,t.2.2.2,t.2.2.1]
  have hc : ∀ t, ContDiffOn ℝ ∞ (c t) U := fun t =>
    contDiffOn_const.sub ((hP _ _).mul (hP _ _))
  have hz : ∀ t, c t x₀ = 0 := by
    rintro ⟨i,j,k,l⟩
    by_cases hi : i = j <;> by_cases hk : k = l <;> simp [c,h0,hi,hk]
  obtain ⟨V,d,δ,hV,hx',sub,hδ,hsmall,hd,hbound,hdc⟩ := small_extension hU hx hc hz
  refine ⟨V,d,w,δ,hV,hx',sub,fun χ hχ => mul_test_memLp μ hu hχ.1,
    hδ,hsmall,hd,hbound,fun _ => le_rfl,?_⟩
  intro χ hχ
  obtain ⟨m,a,v,ha,hv,hcut⟩ := cutoff_expansion b hV
    (fun i j => (hP i j).mono sub) (fun i => (hQ i).mono sub)
    (fun i j => (hR i j).mono sub) (fun i => (hS i).mono sub) hχ
  refine ⟨m,a,v,ha,hv,?_⟩
  intro f hf
  have hχf := hχ.mul_right hf.1
  have heq : (∫ x, u x * fourth b P Q R S (χ * f) x ∂μ) = 0 := by
    have h := he (χ * f) ⟨hχf.1,hχf.2.trans sub⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at h
    · exact h
    · intro x hx
      rw [fourth_zero_outside b hχf P R Q S (fun hv => hx (sub hv)),mul_zero]
  refine integrate_expansion b μ hu hχ.1 hf heq d w hd a v (fun i => (ha i).1) ?_
  intro x
  by_cases hy : x ∈ V
  · have he' (i) : d i x = c i x := hdc i x hy
    simpa only [Fintype.sum_prod_type,he',c,w] using hcut f hf x hy
  · have h₁ : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.2 h))
    have h₂ (i) : a i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy ((ha i).2 h))
    simp [h₁,h₂,fourth_zero_outside b hχf P R Q S hy]

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
