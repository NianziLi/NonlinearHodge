import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSectionBound
import ComplexFiberBundle.Geometry.HodgeVariation.SourceDensity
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

open private restrict_integral from ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

private theorem product_le_lp {K : Set ℂ} (hK : IsCompact K)
    {f g : ℂ → ℂ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    {C : ℝ} (h : lpNorm f 2 (volume.restrict K) ≤ C) :
    (∫ z in K, (f z * g z).re) ≤ C^2 + ∫ z in K, ‖g z‖^2 := by
  have hl : lpNorm f 2 (volume.restrict K) = Real.sqrt (∫ z in K, ‖f z‖^2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hf.aestronglyMeasurable_of_isCompact hK hK.measurableSet),Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,one_div]
  rw [hl] at h
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hu
  have h₁ : Integrable (fun z => ‖f z‖ ^ 2) (volume.restrict K) := (hf.norm.pow 2).integrableOn_compact hK
  have h₂ : Integrable (fun z => ‖g z‖ ^ 2) (volume.restrict K) := (hg.norm.pow 2).integrableOn_compact hK
  refine le_trans ?_ (add_le_add hu le_rfl)
  rw [← integral_add h₁ h₂]
  refine integral_mono ((Complex.continuous_re.comp_continuousOn
    (hf.mul hg)).integrableOn_compact hK) (h₁.add h₂) ?_
  intro z
  have he := Complex.re_le_norm (f z * g z)
  rw [norm_mul] at he
  change (f z * g z).re ≤ ‖f z‖^2 + ‖g z‖^2
  nlinarith only [he,sq_nonneg (‖f z‖ - ‖g z‖),sq_nonneg ‖f z‖,sq_nonneg ‖g z‖]

private theorem window_bound (A : Windows j) (a : X) (η : MixedForm J)
    (s : ℕ → Sec J)
    (hs : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l, ∃ C : ℝ, ∀ n,
      lpNorm (fun z => (Module.finBasis ℂ L).coord l ((s n).val i z))
        2 (volume.restrict K) ≤ C) :
    ∃ C : ℝ, ∀ n, (∫ z, A.piece
      (fun i w => (P.reduction.pair ((s n).val i w) (η.val i w)).re) a (A.win a).idx z) ≤ C := by
  let i := (A.win a).idx
  let K := (j.e i) '' (A.win a).K
  have hK : IsCompact K := (A.win a).compact.image_of_continuousOn
    ((j.e i).continuousOn.mono (A.win a).inside)
  have hi : K ⊆ (j.e i).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (j.e i).map_source ((A.win a).inside hx)
  let e := Module.finBasis ℂ L
  let f := fun n k z => e.coord k ((s n).val i z)
  let g := fun k z => (A.weight a ((j.e i).symm z) : ℂ) * P.reduction.pair (e k) (η.val i z)
  have hf (n k) : ContinuousOn (f n k) K :=
    fun z hz => ((s n).property.2.1 i z (hi hz) (e.coord k)).continuousAt.continuousWithinAt
  have hg (k) : ContinuousOn (g k) K := by
    intro z hz
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (A.weight_smooth a i z (hi hz)).continuousAt).mul
        (η.property.2.1 i z (hi hz) (P.reduction.pair (e k))).continuousAt).continuousWithinAt
  choose C hC using hs i K hK hi
  refine ⟨∑ k, ((C k)^2 + ∫ z in K, ‖g k z‖^2),fun n => ?_⟩
  let F := fun j w => (P.reduction.pair ((s n).val j w) (η.val j w)).re
  have hoff (z : ℂ) (hz : z ∉ K) : A.piece F a i z = 0 := by
    by_cases ht : z ∈ (j.e i).target
    · have hn : (j.e i).symm z ∉ (A.win a).K := fun h => hz ⟨_,h,(j.e i).right_inv ht⟩
      rw [A.piece_on F a i ht,A.weight_off a _ hn,zero_mul]
    exact A.piece_off F a i ht
  have he (z : ℂ) (hz : z ∈ K) :
      A.piece F a i z = ∑ k, (f n k z * g k z).re := by
    rw [A.piece_on F a i (hi hz),← Complex.re_sum]
    have h : P.reduction.pair ((s n).val i z) (η.val i z) =
        ∑ k, f n k z * P.reduction.pair (e k) (η.val i z) := by
      conv_lhs => rw [← e.sum_repr ((s n).val i z)]
      simp only [f,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul,Module.Basis.coord_apply]
    have h' : (∑ k, f n k z * g k z) =
        (A.weight a ((j.e i).symm z) : ℂ) * P.reduction.pair ((s n).val i z) (η.val i z) := by
      rw [h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    rw [h',Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (∫ z, A.piece F a i z) ≤ _
  rw [restrict_integral _ _ hK.measurableSet hoff]
  rw [setIntegral_congr_fun hK.measurableSet he,integral_finsetSum]
  · exact Finset.sum_le_sum fun k _ => product_le_lp hK (hf n k) (hg k) (hC k n)
  · exact fun k _ => (Complex.continuous_re.comp_continuousOn
      ((hf n k).mul (hg k))).integrableOn_compact hK

theorem source_bounded_on_unit_sequences [CompactSpace X] [T2Space X]
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (η : MixedForm J) (s : ℕ → Sec J)
    (hs : ∀ n, gaugePair P (gaugeD P (s n)) (gaugeD P (s n)) ≤ 1) :
    ∃ C : ℝ, ∀ n, sourceTerm P η (s n) ≤ C := by
  let A := Classical.choice (windows_exist j)
  choose C hC using fun a => window_bound P A a η s (bounded_unit_sections P h s hs)
  exact ⟨∑ a ∈ A.patches, C a,fun n => Finset.sum_le_sum fun a _ => hC a n⟩

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
