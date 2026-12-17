import ComplexFiberBundle.Geometry.HodgeVariation.ChartL2Limit
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {K U : Set ℂ} {f g : ℕ → ℂ → ℂ} {F G : ℂ → ℂ}

/-- Weak convergence on a compact set against every continuous scalar
coefficient. The integrals include the required absolute integrability. -/
def CompactTestLimit (K : Set ℂ) (f : ℕ → ℂ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ χ : ℂ → ℂ, ContinuousOn χ K →
    (∀ n, Integrable (fun z => f n z * χ z) (volume.restrict K)) ∧
    Integrable (fun z => F z * χ z) (volume.restrict K) ∧
    Tendsto (fun n => ∫ z in K, f n z * χ z) atTop (𝓝 (∫ z in K, F z * χ z))

private lemma compact_two {χ : ℂ → ℂ} (hK : IsCompact K) (hc : ContinuousOn χ K) :
    MemLp χ 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq_norm
    (hc.aestronglyMeasurable_of_isCompact hK hK.measurableSet)).mpr
    (ContinuousOn.integrableOn_compact hK (hc.norm.pow 2))

private lemma two_tendsto {μ : Measure ℂ} (hf : ∀ n, MemLp (f n) 2 μ)
    (hF : MemLp F 2 μ) (ht : Tendsto (fun n => lpNorm (fun z => f n z - F z) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hF.toLp F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (n : ℕ) : ‖(hf n).toLp (f n) - hF.toLp F‖ =
      lpNorm (fun z => f n z - F z) 2 μ := by
    rw [← (hf n).toLp_sub hF,Lp.norm_toLp,toReal_eLpNorm]
    rfl
  simp only [he]
  exact ht

private lemma two_pair {μ : Measure ℂ} (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) :
    inner ℂ (hf.toLp F) (hg.toLp G) = ∫ z, conj (F z) * G z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply,mul_comm]

theorem compactTestLimits (hK : IsCompact K) (hc : ∀ n, ContinuousOn (f n) K)
    (hF : MemLp F 2 (volume.restrict K))
    (ht : Tendsto (fun n => lpNorm (fun z => f n z - F z) 2 (volume.restrict K))
      atTop (𝓝 0)) :
    CompactTestLimit K f F ∧ CompactTestLimit K (fun n z => conj (f n z)) (fun z => conj (F z)) := by
  have hf (n) := compact_two hK (hc n)
  have h := two_tendsto hf hF ht
  constructor
  · intro χ hχ
    have hg := compact_two hK hχ
    refine ⟨fun n => (hf n).integrable_mul hg,hF.integrable_mul hg,?_⟩
    have h' := (tendsto_const_nhds (x := hg.star.toLp (star χ))).inner (𝕜 := ℂ) h
    simpa only [two_pair,Pi.star_apply,starRingEnd_apply,star_star,mul_comm] using h'
  · intro χ hχ
    have hg := compact_two hK hχ
    refine ⟨fun n => (hf n).star.integrable_mul hg,hF.star.integrable_mul hg,?_⟩
    have h' := h.inner (𝕜 := ℂ) (tendsto_const_nhds (x := hg.toLp χ))
    simpa only [two_pair] using h'

namespace CompactTestLimit

lemma fixed (hK : IsCompact K) (h : ContinuousOn F K) :
    CompactTestLimit K (fun _ => F) F := by
  intro χ hχ
  have hi : IntegrableOn (fun z => F z * χ z) K volume := ContinuousOn.integrableOn_compact hK (h.mul hχ)
  exact ⟨fun _ => hi,hi,tendsto_const_nhds⟩

lemma sub (hf : CompactTestLimit K f F) (hg : CompactTestLimit K g G) :
    CompactTestLimit K (fun n z => f n z - g n z) (fun z => F z - G z) := by
  intro χ hχ
  obtain ⟨h₁,h₂,h₃⟩ := hf χ hχ
  obtain ⟨h₄,h₅,h₆⟩ := hg χ hχ
  simp only [sub_mul]
  refine ⟨fun n => (h₁ n).sub (h₄ n),h₂.sub h₅,?_⟩
  simp only [integral_sub (h₁ _) (h₄ _),integral_sub h₂ h₅]
  exact h₃.sub h₆

lemma mul (hf : CompactTestLimit K f F) (ha : ContinuousOn G K) :
    CompactTestLimit K (fun n z => f n z * G z) (fun z => F z * G z) := by
  intro χ hχ
  simp only [mul_assoc]
  exact hf _ (ha.mul hχ)

lemma sum {ι : Type*} [Fintype ι] {p : ι → ℕ → ℂ → ℂ} {P : ι → ℂ → ℂ}
    (h : ∀ i, CompactTestLimit K (p i) (P i)) :
    CompactTestLimit K (fun n z => ∑ i, p i n z) (fun z => ∑ i, P i z) := by
  intro χ hχ
  simp only [Finset.sum_mul]
  have hf (n : ℕ) (i : ι) (_ : i ∈ Finset.univ) := (h i χ hχ).1 n
  have hg (i : ι) (_ : i ∈ Finset.univ) := (h i χ hχ).2.1
  refine ⟨fun n => integrable_finsetSum _ (hf n),integrable_finsetSum _ hg,?_⟩
  simp only [integral_finsetSum _ (hf _),integral_finsetSum _ hg]
  exact tendsto_finsetSum _ fun i _ => (h i χ hχ).2.2

end CompactTestLimit

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]

/-- A variable antilinear scalar functional tests coordinates against
continuous coefficients, via the conjugate coordinate expansion. -/
theorem ChartL2Limit.antilinear {s : ℕ → ℂ → L} {S : ℂ → L}
    (h : ChartL2Limit U s S) (hK : IsCompact K) (hk : K ⊆ U)
    (hs : ∀ n, ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (l ∘ s n) K)
    (A : ℂ → L →ₛₗ[starRingEnd ℂ] ℂ) (ha : ∀ x, ContinuousOn (fun z => A z x) K) :
    CompactTestLimit K (fun n z => A z (s n z)) (fun z => A z (S z)) := by
  let e := Module.finBasis ℂ L
  have he (z : ℂ) (x : L) :
      A z x = ∑ i, conj (e.coord i x) * A z (e i) := by
    conv_lhs => rw [← e.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smulₛₗ (A z) (e.coord i x) (e i)
  have hi (i : Fin (Module.finrank ℂ L)) :=
    (compactTestLimits hK (fun n => hs n (e.coord i))
      (h K hK hk (e.coord i)).1 (h K hK hk (e.coord i)).2).2.mul (ha (e i))
  have he₁ : (fun n z => A z (s n z)) = fun n z => ∑ i, conj (e.coord i (s n z)) * A z (e i) :=
    funext fun n => funext fun z => he z (s n z)
  have he₂ : (fun z => A z (S z)) = fun z => ∑ i, conj (e.coord i (S z)) * A z (e i) :=
    funext fun z => he z (S z)
  rw [he₁,he₂]
  exact CompactTestLimit.sum hi

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
