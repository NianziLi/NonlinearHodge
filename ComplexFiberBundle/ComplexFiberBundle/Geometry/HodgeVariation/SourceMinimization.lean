import ComplexFiberBundle.Geometry.HodgeVariation.SourceDensity
import ComplexFiberBundle.Geometry.HodgeVariation.RapidGaugeSequence

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


namespace PositivePair

variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {G : V → V → ℝ} (B : PositivePair G)
include B

/-- A smooth linear source bounded in the energy seminorm yields a
minimizing sequence, even before a completion is chosen. -/
theorem minimize_source (D : E →ₗ[ℂ] V) (φ : E → ℝ)
    (hadd : ∀ x y, φ (x+y) = φ x + φ y)
    (hreal : ∀ (a : ℝ) x, φ ((a:ℂ) • x) = a * φ x)
    (he : ∃ C : ℝ, ∀ s, φ s ^ 2 ≤ C * G (D s) (D s)) :
    ∃ s : ℕ → E,
      (∀ n m, G (D (s n - s m)) (D (s n - s m)) ≤
        2 * (((1/2:ℝ)^n)^4 + ((1/2:ℝ)^m)^4)) ∧
      ∀ t, Tendsto (fun n => G (D t) (D (s n)) + φ t) atTop (𝓝 0) := by
  let H := fun s => G (D s) (D s) + 2 * φ s
  let a := sInf (range H)
  have hne : (range H).Nonempty := range_nonempty _
  have hb : BddBelow (range H) := by
    obtain ⟨C,hC⟩ := he
    let k := |C| + 1
    have hk : 0 < k := by unfold k; positivity
    refine ⟨-k,?_⟩
    rintro _ ⟨s,rfl⟩
    have hs := (hC s).trans (mul_le_mul_of_nonneg_right
      (show C ≤ k by unfold k; linarith [le_abs_self C]) (B.nonneg _))
    apply (mul_le_mul_iff_right₀ hk).mp
    unfold H
    linarith only [hs,sq_nonneg (φ s + k)]
  have hl (s) : a ≤ H s := csInf_le hb (mem_range_self s)
  have hs (n : ℕ) : ∃ s, H s < a + ((1/2:ℝ)^n)^4 := by
    have ha : a < a + ((1/2:ℝ)^n)^4 := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_,⟨s,rfl⟩,h⟩ := exists_lt_of_csInf_lt hne ha
    exact ⟨s,h⟩
  choose s h using hs
  refine ⟨s,?_,?_⟩
  · intro n m
    have hi := hl ((2:ℂ)⁻¹ • (s n + s m))
    have hn := h n
    have hm := h m
    have hhalf (v : E) : φ ((2:ℂ)⁻¹ • v) = (2:ℝ)⁻¹ * φ v := by
      simpa using hreal ((2:ℝ)⁻¹) v
    unfold H at hi hn hm
    rw [map_smul,map_add,hhalf,hadd] at hi
    rw [map_sub]
    linarith only [B.parallelogram (D (s n)) (D (s m)),hi,hn,hm]
  · intro t
    let k := G (D t) (D t) + 1
    have hk : 0 < k := add_pos_of_nonneg_of_pos (B.nonneg _) one_pos
    have hsq (n : ℕ) :
        (G (D t) (D (s n)) + φ t) ^ 2 ≤ ((1/2:ℝ)^n)^4 * k := by
      let c := (G (D t) (D (s n)) + φ t) / k
      have hc : c * k = G (D t) (D (s n)) + φ t := div_mul_cancel₀ _ hk.ne'
      have hr : H (s n - (c:ℂ) • t) =
          H (s n) - 2 * c * (G (D t) (D (s n)) + φ t) + c^2 * G (D t) (D t) := by
        have hp : φ (s n - (c:ℂ) • t) = φ (s n) - c * φ t := by
          rw [sub_eq_add_neg,← neg_smul,← Complex.ofReal_neg,hadd,hreal]
          ring
        unfold H
        rw [map_sub,map_smul,B.affine,hp]
        ring
      have hh := hl (s n - (c:ℂ) • t)
      rw [hr,← hc] at hh
      have he' : c^2 * k ≤ ((1/2:ℝ)^n)^4 := by
        have hdef : k = G (D t) (D t) + 1 := rfl
        rw [hdef] at hh ⊢
        linarith only [hh,h n,sq_nonneg c]
      rw [← hc,mul_pow]
      simpa only [sq k,mul_assoc] using mul_le_mul_of_nonneg_right he' hk.le
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).pow 4
    have hz : Tendsto (fun n => (G (D t) (D (s n)) + φ t) ^ 2) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => sq_nonneg _) hsq
      simpa using ht.mul_const k
    have hv := hz.sqrt
    simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using hv

end PositivePair

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end