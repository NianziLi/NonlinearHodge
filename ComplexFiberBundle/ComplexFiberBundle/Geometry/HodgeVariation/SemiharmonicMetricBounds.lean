import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

/-- Smooth coordinate functions stay smooth under the pointwise adjoint
of the compact reduction. -/
theorem dag_smooth (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (l : L →ₗ[ℂ] ℂ) (f : ℂ → L)
    (hf : ∀ a : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun x => a (f x)) z) :
    ContDiffAt ℝ ∞ (fun x => l (P.dag i x (f x))) z := by
  let R := reductionAtlas P
  have h : ContDiffAt ℝ ∞ (fun w => R.frame (f w)) z := by
    apply contDiffAt_pi.mpr
    intro k
    let π : Column R.rank →ₗ[ℂ] ℂ := LinearMap.proj k
    exact hf (π.comp R.frame.toLinearMap)
  have ha : ContDiffAt ℝ ∞ (fun w => R.frame (P.dag i w (f w))) z := by
    have e : (fun w => R.frame (P.dag i w (f w))) =
        fun w => -(R.rho i w (R.frame (f w))) := by
      funext w
      rw [← reductionAtlas_adj]
      simp only [R,RealFormAtlas.adj,RealFormAtlas.sigma,inFiber,
        map_neg,LinearEquiv.apply_symm_apply]
    rw [e]
    exact ((R.smooth i z hz).clm_apply h).neg
  let ev : Column R.rank →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap ((l.comp R.frame.symm.toLinearMap).restrictScalars ℝ)
  have he : (fun w => l (P.dag i w (f w))) =
      fun w => ev (R.frame (P.dag i w (f w))) := by
    funext w
    change l _ = l (R.frame.symm (R.frame _))
    rw [LinearEquiv.symm_apply_apply]
  rw [he]
  exact ev.contDiff.contDiffAt.comp z ha

private abbrev Coords (L : Type*) [LieRing L] [LieAlgebra ℂ L] :=
  Fin (Module.finrank ℂ L) → ℂ

private def sqMetric (P : HiggsData J) (i : ι) (z : ℂ) (x : Coords L) : ℝ :=
  let v := (Module.finBasis ℂ L).equivFun.symm x
  (P.reduction.pair v (P.dag i z v)).re

private lemma sqMetric_expand (P : HiggsData J) (i : ι) (z : ℂ) (x : Coords L) :
    sqMetric P i z x = (∑ l, star (x l) * ∑ k, x k *
      P.reduction.pair ((Module.finBasis ℂ L) k)
        (P.dag i z ((Module.finBasis ℂ L) l))).re := by
  let b := Module.finBasis ℂ L
  have he : b.equivFun.symm x = ∑ k, x k • b k := by
    have h := b.sum_repr (b.equivFun.symm x)
    change ∑ k, b.equivFun (b.equivFun.symm x) k • b k = _ at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  change (P.reduction.pair (b.equivFun.symm x) (P.dag i z (b.equivFun.symm x))).re = _
  rw [he]
  simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

private lemma continuous_sqMetric (P : HiggsData J) (i : ι) (K : Set ℂ)
    (hsub : K ⊆ (j.e i).target) :
    ContinuousOn (fun a : ℂ × Coords L => sqMetric P i a.1 a.2)
      (K ×ˢ Metric.sphere 0 1) := by
  simp only [sqMetric_expand]
  refine Complex.continuous_re.comp_continuousOn ?_
  refine continuousOn_finsetSum _ fun l _ => ContinuousOn.mul
    (((continuous_apply l).comp continuous_snd).continuousOn.star) ?_
  refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul
    ((continuous_apply k).comp continuous_snd).continuousOn ?_
  intro a ha
  let b := Module.finBasis ℂ L
  have h := dag_smooth P i a.1 (hsub ha.1) (P.reduction.pair (b k)) (fun _ => b l)
    (fun _ => contDiffAt_const)
  exact (h.continuousAt.comp continuousAt_fst).continuousWithinAt

private lemma sqMetric_scale (P : HiggsData J) (i : ι) (z : ℂ) (x : Coords L) (r : ℝ) :
    sqMetric P i z ((r : ℂ) • x) = r ^ 2 * sqMetric P i z x := by
  simp only [sqMetric,map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The squared coordinate functions are uniformly controlled by the
positive Hermitian form on each compact subset of a holomorphic chart. -/
theorem fiber_metric_bound (P : HiggsData J) (i : ι) (K : Set ℂ)
    (hK : IsCompact K) (hsub : K ⊆ (j.e i).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ v : L, ∀ k,
      ‖(Module.finBasis ℂ L).coord k v‖ ^ 2 ≤ C * (P.reduction.pair v (P.dag i z v)).re := by
  let e : L ≃ₗ[ℂ] Coords L := (Module.finBasis ℂ L).equivFun
  have hpos : ∀ a ∈ K ×ˢ Metric.sphere (0 : Coords L) 1, 0 < sqMetric P i a.1 a.2 := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    have hx' : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    have hv : e.symm x ≠ 0 := by
      intro eq
      have : x = 0 := by simpa using congrArg e eq
      simp [this] at hx'
    change 0 < (P.reduction.pair (e.symm x) (P.dag i z (e.symm x))).re
    rw [P.reduction.symmetric]
    exact fiberMetric_pos P i z (hsub hz) _ hv
  obtain ⟨δ,hδ,h⟩ := (hK.prod (isCompact_sphere (0 : Coords L) 1)).exists_forall_le'
    (continuous_sqMetric P i K hsub) hpos
  refine ⟨δ⁻¹,inv_pos.mpr hδ,?_⟩
  intro z hz v k
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖e v‖ := norm_pos_iff.mpr (by simpa using hv)
  have hx : ((‖e v‖⁻¹ : ℝ) : ℂ) • e v ∈ Metric.sphere (0 : Coords L) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  have hl := h (z,((‖e v‖⁻¹ : ℝ) : ℂ) • e v) ⟨hz,hx⟩
  change δ ≤ sqMetric P i z (((‖e v‖⁻¹ : ℝ) : ℂ) • e v) at hl
  rw [sqMetric_scale,inv_pow,le_inv_mul_iff₀ (pow_pos hn 2)] at hl
  have he : sqMetric P i z (e v) = (P.reduction.pair v (P.dag i z v)).re := by
    change (P.reduction.pair (e.symm (e v)) (P.dag i z (e.symm (e v)))).re = _
    rw [LinearEquiv.symm_apply_apply]
  rw [he,mul_comm _ δ] at hl
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (e v) k) 2)
    ((le_inv_mul_iff₀ hδ).mpr hl)

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
