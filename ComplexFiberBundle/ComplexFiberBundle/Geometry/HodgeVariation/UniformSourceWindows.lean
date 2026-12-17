import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSourceBound
import Batteries.Tactic.OpenPrivate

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

open private product_le_lp from ComplexFiberBundle.Geometry.HodgeVariation.GaugeSourceWindows
open private restrict_integral from ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

private theorem weighted_square_le (A : Windows j) (a : X) (ha : a ∈ A.patches)
    (i : ι) {K : Set ℂ} (hK : IsCompact K) (hi : K ⊆ (j.e i).target)
    {g : ℂ → ℂ} (hg : ContinuousOn g K)
    {D : ℝ} (hd : lpNorm g 2 (volume.restrict K) ≤ D) :
    (∫ z in K, ‖(A.weight a ((j.e i).symm z) : ℂ) * g z‖^2) ≤ D^2 := by
  have hw (b : X) (x : X) : 0 ≤ A.weight b x :=
    div_nonneg ((A.win b).nn x) (A.mass_pos x).le
  have hw' (x : X) : A.weight a x ≤ 1 := by
    rw [← A.weight_sum x]
    exact Finset.single_le_sum (f := fun b => A.weight b x) (fun b _ => hw b x) ha
  have hc : ContinuousOn (fun z => (A.weight a ((j.e i).symm z) : ℂ)) K := by
    intro z hz
    exact (Complex.continuous_ofReal.continuousAt.comp
      (A.weight_smooth a i z (hi hz)).continuousAt).continuousWithinAt
  have he : lpNorm g 2 (volume.restrict K) = Real.sqrt (∫ z in K, ‖g z‖^2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hg.aestronglyMeasurable_of_isCompact hK hK.measurableSet),Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,one_div]
  rw [he] at hd
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
  rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hu
  refine le_trans ?_ hu
  refine integral_mono (((hc.mul hg).norm.pow 2).integrableOn_compact hK)
    ((hg.norm.pow 2).integrableOn_compact hK) (fun z => ?_)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw' _)

private theorem uniform_window_bound (A : Windows j) (a : X) (ha : a ∈ A.patches)
    (η : ℕ → MixedForm J)
    (hη : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
      ∃ C : ℝ, ∀ n, lpNorm (fun z => l ((η n).val i z)) 2 (volume.restrict K) ≤ C)
    (s : ℕ → Sec J)
    (hs : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l, ∃ C : ℝ, ∀ n,
      lpNorm (fun z => (Module.finBasis ℂ L).coord l ((s n).val i z))
        2 (volume.restrict K) ≤ C) :
    ∃ C : ℝ, ∀ n, (∫ z, A.piece
      (fun i w => (P.reduction.pair ((s n).val i w) ((η n).val i w)).re) a (A.win a).idx z) ≤ C := by
  let i := (A.win a).idx
  let K := (j.e i) '' (A.win a).K
  have hK : IsCompact K := (A.win a).compact.image_of_continuousOn
    ((j.e i).continuousOn.mono (A.win a).inside)
  have hi : K ⊆ (j.e i).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (j.e i).map_source ((A.win a).inside hx)
  let e := Module.finBasis ℂ L
  let f := fun n k z => e.coord k ((s n).val i z)
  let g := fun n k z => (A.weight a ((j.e i).symm z) : ℂ) * P.reduction.pair (e k) ((η n).val i z)
  have hf (n k) : ContinuousOn (f n k) K :=
    fun z hz => ((s n).property.2.1 i z (hi hz) (e.coord k)).continuousAt.continuousWithinAt
  have hg (n k) : ContinuousOn (g n k) K := by
    intro z hz
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (A.weight_smooth a i z (hi hz)).continuousAt).mul
        ((η n).property.2.1 i z (hi hz) (P.reduction.pair (e k))).continuousAt).continuousWithinAt
  choose C hC using hs i K hK hi
  choose D hD using fun k => hη i K hK hi (P.reduction.pair (e k))
  have hsq (n k) : (∫ z in K, ‖g n k z‖^2) ≤ (D k)^2 :=
    weighted_square_le A a ha i hK hi
      (fun z hz => ((η n).property.2.1 i z (hi hz)
        (P.reduction.pair (e k))).continuousAt.continuousWithinAt) (hD k n)
  refine ⟨∑ k, ((C k)^2 + (D k)^2),fun n => ?_⟩
  let F := fun j w => (P.reduction.pair ((s n).val j w) ((η n).val j w)).re
  have hoff (z : ℂ) (hz : z ∉ K) : A.piece F a i z = 0 := by
    by_cases ht : z ∈ (j.e i).target
    · have hn : (j.e i).symm z ∉ (A.win a).K := fun h => hz ⟨_,h,(j.e i).right_inv ht⟩
      rw [A.piece_on F a i ht,A.weight_off a _ hn,zero_mul]
    exact A.piece_off F a i ht
  have he (z : ℂ) (hz : z ∈ K) :
      A.piece F a i z = ∑ k, (f n k z * g n k z).re := by
    rw [A.piece_on F a i (hi hz),← Complex.re_sum]
    have h : P.reduction.pair ((s n).val i z) ((η n).val i z) =
        ∑ k, f n k z * P.reduction.pair (e k) ((η n).val i z) := by
      conv_lhs => rw [← e.sum_repr ((s n).val i z)]
      simp only [f,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul,Module.Basis.coord_apply]
    have h' : (∑ k, f n k z * g n k z) =
        (A.weight a ((j.e i).symm z) : ℂ) * P.reduction.pair ((s n).val i z) ((η n).val i z) := by
      rw [h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    rw [h',Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (∫ z, A.piece F a i z) ≤ _
  rw [restrict_integral _ _ hK.measurableSet hoff]
  rw [setIntegral_congr_fun hK.measurableSet he,integral_finsetSum]
  · exact Finset.sum_le_sum fun k _ => (product_le_lp hK (hf n k) (hg n k) (hC k n)).trans
      (add_le_add le_rfl (hsq n k))
  · exact fun k _ => (Complex.continuous_re.comp_continuousOn
      ((hf n k).mul (hg n k))).integrableOn_compact hK

theorem uniform_source_on_unit_sequences [CompactSpace X] [T2Space X]
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (η : ℕ → MixedForm J)
    (hη : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
      ∃ C : ℝ, ∀ n, lpNorm (fun z => l ((η n).val i z)) 2 (volume.restrict K) ≤ C) (s : ℕ → Sec J)
    (hs : ∀ n, gaugePair P (gaugeD P (s n)) (gaugeD P (s n)) ≤ 1) :
    ∃ C : ℝ, ∀ n, sourceTerm P (η n) (s n) ≤ C := by
  let A := Classical.choice (windows_exist j)
  choose! C hC using fun a ha => uniform_window_bound P A a ha η hη s
    (bounded_unit_sections P h s hs)
  exact ⟨∑ a ∈ A.patches, C a,fun n => Finset.sum_le_sum fun a ha => hC a ha n⟩

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
