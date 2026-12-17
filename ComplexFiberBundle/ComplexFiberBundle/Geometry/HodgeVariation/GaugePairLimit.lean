import ComplexFiberBundle.Geometry.HodgeVariation.GaugeDensity
import ComplexFiberBundle.Geometry.HodgeVariation.ChartL2Limit
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicMetricBounds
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

open private sqMetric continuous_sqMetric sqMetric_scale from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicMetricBounds

private def coordinateSquares (v : L) : ℝ :=
  ∑ k, ‖(Module.finBasis ℂ L).coord k v‖ ^ 2

/-- The reverse comparison to the coordinate estimate, uniform on a compact
part of a chart. It also covers the zero dimensional Lie algebra. -/
theorem fiber_metric_upper (i : ι) (K : Set ℂ)
    (hK : IsCompact K) (hsub : K ⊆ (j.e i).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ v : L,
      (P.reduction.pair v (P.dag i z v)).re ≤ C * ∑ k, ‖(Module.finBasis ℂ L).coord k v‖ ^ 2 := by
  let e := (Module.finBasis ℂ L).equivFun
  obtain ⟨B,h⟩ := (hK.prod (isCompact_sphere (0 : Fin (Module.finrank ℂ L) → ℂ) 1)).exists_bound_of_continuousOn
    (continuous_sqMetric P i K hsub)
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro z hz v
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖e v‖ := norm_pos_iff.mpr (by simpa using hv)
  have hx : ((‖e v‖⁻¹ : ℝ) : ℂ) • e v ∈ Metric.sphere (0 : Fin (Module.finrank ℂ L) → ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  have hl := h (z,((‖e v‖⁻¹ : ℝ) : ℂ) • e v) ⟨hz,hx⟩
  change ‖sqMetric P i z (((‖e v‖⁻¹ : ℝ) : ℂ) • e v)‖ ≤ B at hl
  have hu := (le_abs_self _).trans (hl.trans (le_max_left B 0))
  rw [sqMetric_scale,inv_pow,inv_mul_le_iff₀ (pow_pos hn 2)] at hu
  have he : sqMetric P i z (e v) = (P.reduction.pair v (P.dag i z v)).re := by
    change (P.reduction.pair (e.symm (e v)) (P.dag i z (e.symm (e v)))).re = _
    rw [LinearEquiv.symm_apply_apply]
  rw [he,mul_comm] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  have hnn : 0 ≤ ∑ k, ‖(Module.finBasis ℂ L).coord k v‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hnn).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k =>
    (Real.le_sqrt (norm_nonneg _) hnn).mpr ?_
  exact Finset.single_le_sum (f := fun k => ‖(Module.finBasis ℂ L).coord k v‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

private theorem coordSquares_cont {r : ℂ → ℂ} (u : forms J r) (i : ι)
    {K : Set ℂ} (hi : K ⊆ (j.e i).target) :
    ContinuousOn (fun z => coordinateSquares (u.val i z)) K := by
  refine continuousOn_finsetSum _ fun k _ => ContinuousOn.pow (ContinuousOn.norm ?_) _
  exact fun z hz => (u.property.2.1 i z (hi hz)
    ((Module.finBasis ℂ L).coord k)).continuousAt.continuousWithinAt

private theorem coordSquares_limit {r : ℂ → ℂ} (u : ℕ → forms J r) (v : forms J r)
    (i : ι) (K : Set ℂ) (hK : IsCompact K) (hi : K ⊆ (j.e i).target)
    (h : ChartL2Limit (j.e i).target (fun n => (u n).val i) (v.val i)) :
    Tendsto (fun n => ∫ z in K, coordinateSquares ((u n - v).val i z)) atTop (𝓝 0) := by
  let b := Module.finBasis ℂ L
  let f := fun k n z => b.coord k ((u n - v).val i z)
  have hf (k n) : ContinuousOn (f k n) K :=
    fun z hz => ((u n - v).property.2.1 i z (hi hz) (b.coord k)).continuousAt.continuousWithinAt
  have hsq (k n) : (∫ z in K, ‖f k n z‖ ^ 2) = lpNorm (f k n) 2 (volume.restrict K) ^ 2 := by
    have hl : lpNorm (f k n) 2 (volume.restrict K) = Real.sqrt (∫ z in K, ‖f k n z‖^2) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((hf k n).aestronglyMeasurable_of_isCompact hK hK.measurableSet),Real.sqrt_eq_rpow]
      simp only [ENNReal.toReal_ofNat,Real.rpow_two,one_div]
    rw [hl,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  have ht (k) : Tendsto (fun n => ∫ z in K, ‖f k n z‖ ^ 2) atTop (𝓝 0) := by
    have h' := (h K hK hi (b.coord k)).2
    have he (n) : f k n = fun z => b.coord k ((u n).val i z) - b.coord k (v.val i z) :=
      funext fun _ => map_sub (b.coord k) _ _
    simp_rw [hsq]
    simpa only [he,zero_pow (by decide : 2 ≠ 0)] using h'.pow 2
  have ht' := tendsto_finsetSum (f := fun k n => ∫ z in K, ‖f k n z‖ ^ 2)
    (a := fun _ => (0:ℝ)) Finset.univ (fun k _ => ht k)
  rw [Finset.sum_const_zero] at ht'
  refine ht'.congr' (Eventually.of_forall fun n => ?_)
  change (∑ k, ∫ z in K, ‖f k n z‖ ^ 2) = ∫ z in K, ∑ k, ‖f k n z‖ ^ 2
  exact (integral_finsetSum _ fun k _ => ((hf k n).norm.pow 2).integrableOn_compact hK).symm

private theorem windows_pair_limit (A : Windows j) (a : X) (ha : a ∈ A.patches)
    (w : ℕ → Bar J × Hol J) (v : Bar J × Hol J)
    (hb : ∀ i, ChartL2Limit (j.e i).target (fun n => (w n).1.val i) (v.1.val i))
    (hp : ∀ i, ChartL2Limit (j.e i).target (fun n => (w n).2.val i) (v.2.val i)) :
    Tendsto (fun n => ∫ z, A.piece (gaugeDensity P (w n - v) (w n - v)) a
      (A.win a).idx z) atTop (𝓝 0) := by
  let i := (A.win a).idx
  let K := (j.e i) '' (A.win a).K
  have hK : IsCompact K := (A.win a).compact.image_of_continuousOn
    ((j.e i).continuousOn.mono (A.win a).inside)
  have hi : K ⊆ (j.e i).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (j.e i).map_source ((A.win a).inside hx)
  obtain ⟨C,_,hB⟩ := fiber_metric_upper P i K hK hi
  let F := fun n => gaugeDensity P (w n - v) (w n - v)
  let G := fun n z => coordinateSquares ((w n - v).1.val i z)
  let H := fun n z => coordinateSquares ((w n - v).2.val i z)
  have hG : Tendsto (fun n => ∫ z in K, G n z) atTop (𝓝 0) :=
    coordSquares_limit (fun n => (w n).1) v.1 i K hK hi (hb i)
  have hH : Tendsto (fun n => ∫ z in K, H n z) atTop (𝓝 0) :=
    coordSquares_limit (fun n => (w n).2) v.2 i K hK hi (hp i)
  have ht := (hG.add hH).const_mul C
  rw [zero_add,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg (A.piece_nonneg (gaugeDensity_nonneg P (w n - v)) a i)) ?_
  intro n
  have hoff (z : ℂ) (hz : z ∉ K) : A.piece (F n) a i z = 0 := by
    by_cases ht : z ∈ (j.e i).target
    · have hn : (j.e i).symm z ∉ (A.win a).K := fun h => hz ⟨_,h,(j.e i).right_inv ht⟩
      rw [A.piece_on (F n) a i ht,A.weight_off a _ hn,zero_mul]
    exact A.piece_off (F n) a i ht
  have h₁ : IntegrableOn (G n) K := (coordSquares_cont (w n - v).1 i hi).integrableOn_compact hK
  have h₂ : IntegrableOn (H n) K := (coordSquares_cont (w n - v).2 i hi).integrableOn_compact hK
  change (∫ z, A.piece (F n) a i z) ≤ C * ((∫ z in K, G n z) + ∫ z in K, H n z)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,← integral_add h₁ h₂,← integral_const_mul]
  refine integral_mono_ae (A.piece_integrable (gauge_isDensity P _ _) a).integrableOn
    ((Integrable.add h₁ h₂).const_mul C) ((ae_restrict_mem hK.measurableSet).mono ?_)
  intro z hz
  rw [A.piece_on (F n) a i (hi hz)]
  have hw (y : X) : A.weight a y ≤ 1 := by
    rw [← A.weight_sum y]
    exact Finset.single_le_sum (f := fun b => A.weight b y)
      (fun b _ => div_nonneg ((A.win b).nn _) (A.mass_pos _).le) ha
  refine (mul_le_of_le_one_left (gaugeDensity_nonneg P (w n - v) i z (hi hz)) (hw _)).trans ?_
  change _ ≤ C * (G n z + H n z)
  rw [mul_add]
  exact add_le_add (hB z hz ((w n - v).1.val i z)) (hB z hz ((w n - v).2.val i z))

/-- Strong local convergence of the two components in linear coordinates
implies convergence in the global energy defined by the harmonic metric. -/
theorem gauge_pair_limit [CompactSpace X] [T2Space X] (s : ℕ → Sec J) (b : Bar J) (p : Hol J)
    (hb : ∀ i, ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) (b.val i))
    (hp : ∀ i, ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).2.val i) (p.val i)) :
    Tendsto (fun n => gaugePair P (gaugeD P (s n) - (b,p))
      (gaugeD P (s n) - (b,p))) atTop (𝓝 0) := by
  let A := Classical.choice (windows_exist j)
  let w := fun n => gaugeD P (s n)
  let F := fun a n => ∫ z, A.piece (gaugeDensity P (w n - (b,p)) (w n - (b,p)))
    a (A.win a).idx z
  have h := tendsto_finsetSum (f := F) (a := fun _ => (0:ℝ)) A.patches
    (fun a ha => windows_pair_limit P A a ha w (b,p) hb hp)
  rw [Finset.sum_const_zero] at h
  exact h

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
