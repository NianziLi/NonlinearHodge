import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinHodgeSplit
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Removing compact remainders from the deformation estimates -/

noncomputable section

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {𝕜 : Type*} [RCLike 𝕜]

section CompactRemainder

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

omit [CompleteSpace X] in
theorem norm_le_prod_of_estimate (A : X →L[𝕜] Y) (J : X →L[𝕜] Z) {C : NNReal}
    (estimate : ∀ x, ‖x‖ ≤ C * (‖A x‖ + ‖J x‖)) (x : X) :
    ‖x‖ ≤ (↑(C + C) : ℝ) * ‖(A.prod J) x‖ := by
  let T := A.prod J
  calc
    ‖x‖ ≤ C * (‖A x‖ + ‖J x‖) := estimate x
    _ ≤ C * (max ‖A x‖ ‖J x‖ + max ‖A x‖ ‖J x‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) C.coe_nonneg
    _ = (↑(C + C) : ℝ) * ‖T x‖ := by
      change (C : ℝ) * (_ + _) = (↑(C + C) : ℝ) * max ‖A x‖ ‖J x‖
      push_cast
      ring

/-- The equation and the remainder together give a closed embedding
when their norms control the domain norm. -/
theorem isClosedEmbedding_prod_of_estimate
    (A : X →L[𝕜] Y) (J : X →L[𝕜] Z) {C : NNReal}
    (estimate : ∀ x, ‖x‖ ≤ C * (‖A x‖ + ‖J x‖)) :
    Topology.IsClosedEmbedding (A.prod J) :=
  ((A.prod J).antilipschitz_of_bound (norm_le_prod_of_estimate A J estimate)).isClosedEmbedding
    (A.prod J).uniformContinuous

/-- An injective operator satisfying an estimate with a compact remainder
is bounded below. The estimate first makes the joint operator bounded
below. Compactness and injectivity then exclude unit vectors whose
images under the first operator tend to zero. -/
theorem exists_lowerBound_of_compactRemainder
    (A : X →L[𝕜] Y) (J : X →L[𝕜] Z) (injective : Function.Injective A)
    (compact : IsCompactOperator J) {C : NNReal}
    (estimate : ∀ x, ‖x‖ ≤ C * (‖A x‖ + ‖J x‖)) :
    ∃ B : NNReal, ∀ x, ‖x‖ ≤ B * ‖A x‖ := by
  let T := A.prod J
  have closed : IsClosed (Set.range T) := (isClosedEmbedding_prod_of_estimate A J estimate).isClosed_range
  by_contra noLowerBound
  have witness (n : ℕ) : ∃ v : X, ((n : ℝ) + 1) * ‖A v‖ < ‖v‖ := by
    let B : NNReal := (n : NNReal) + 1
    have h := not_exists.mp noLowerBound B
    push_neg at h
    exact h
  choose v hv using witness
  have vnz (n : ℕ) : ‖v n‖ ≠ 0 := by
    intro h
    have zero : v n = 0 := norm_eq_zero.mp h
    have bad := hv n
    simp [zero] at bad
  let u : ℕ → X := fun n => ((↑(‖v n‖⁻¹) : 𝕜)) • v n
  have norm_u (n : ℕ) : ‖u n‖ = 1 := by
    change ‖(↑(‖v n‖⁻¹) : 𝕜) • v n‖ = 1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (vnz n)]
  have image_bound (n : ℕ) : ‖A (u n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    have positive : 0 < (n : ℝ) + 1 := by positivity
    change ‖A ((↑(‖v n‖⁻¹) : 𝕜) • v n)‖ ≤ _
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    apply (le_div_iff₀ positive).2
    calc
      (‖v n‖⁻¹ * ‖A (v n)‖) * ((n : ℝ) + 1) =
          ‖v n‖⁻¹ * (((n : ℝ) + 1) * ‖A (v n)‖) := by ring
      _ ≤ ‖v n‖⁻¹ * ‖v n‖ :=
        mul_le_mul_of_nonneg_left (hv n).le (inv_nonneg.mpr (norm_nonneg _))
      _ = 1 := inv_mul_cancel₀ (vnz n)
  have small : Tendsto (fun n => A (u n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) image_bound tendsto_one_div_add_atTop_nhds_zero_nat)
  have in_compact (n : ℕ) : J (u n) ∈ closure (J '' Metric.closedBall 0 1) :=
    subset_closure ⟨u n, by rw [Metric.mem_closedBall, dist_zero_right, norm_u], rfl⟩
  have compactLinear : IsCompactOperator (J : X →ₗ[𝕜] Z) := compact
  have closedBallCompact := compactLinear.isCompact_closure_image_closedBall 1
  obtain ⟨z,_,φ,hφ,hz⟩ := closedBallCompact.tendsto_subseq in_compact
  have lim : Tendsto (fun n => T (u (φ n))) atTop (𝓝 (0,z)) :=
    (small.comp hφ.tendsto_atTop).prodMk_nhds hz
  have range_limit := closed.mem_of_tendsto lim (Eventually.of_forall (fun n => ⟨u (φ n),rfl⟩))
  obtain ⟨x,hx⟩ : (0,z) ∈ Set.range T := range_limit
  have hx0 : x = 0 := injective (by
    have fst := congrArg Prod.fst hx
    simpa only [ContinuousLinearMap.map_zero] using! fst)
  have z0 : z = 0 := by
    have snd := congrArg Prod.snd hx
    change J x = z at snd
    rw [hx0,map_zero] at snd
    exact snd.symm
  have zeroLim : Tendsto (fun n => T (u (φ n))) atTop (𝓝 0) := by simpa [z0] using! lim
  have norm_lim : Tendsto (fun n => (↑(C + C) : ℝ) * ‖T (u (φ n))‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using zeroLim.norm.const_mul (↑(C + C) : ℝ)
  have impossible : (1 : ℝ) ≤ 0 := ge_of_tendsto' norm_lim fun n => by
    simpa only [norm_u] using norm_le_prod_of_estimate A J estimate (u (φ n))
  exact (not_le_of_gt zero_lt_one) impossible


/-- An estimate by a compact operator alone makes the closed unit ball
compact, so the domain is finite-dimensional by Riesz's theorem. -/
theorem finiteDimensional_of_compact_bound (J : X →L[𝕜] Z)
    (compact : IsCompactOperator J) {C : NNReal} (bound : ∀ x, ‖x‖ ≤ C * ‖J x‖) :
    FiniteDimensional 𝕜 X := by
  have embedding := (J.antilipschitz_of_bound bound).isClosedEmbedding J.uniformContinuous
  have compactLinear : IsCompactOperator (J : X →ₗ[𝕜] Z) := compact
  have K := compactLinear.isCompact_closure_image_closedBall 1
  have ball : IsCompact (Metric.closedBall (0 : X) 1) :=
    (embedding.isCompact_preimage K).of_isClosed_subset Metric.isClosed_closedBall
      (fun x hx => subset_closure ⟨x,hx,rfl⟩)
  exact FiniteDimensional.of_isCompact_closedBall 𝕜 zero_lt_one ball

end CompactRemainder

variable {G E F V₀ V₁ : Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup V₀] [NormedSpace 𝕜 V₀]
  [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁]

/-- Use the elliptic estimates with compact remainders on the gauge
operator and on the adjoint residual to construct the Hilbert
deformation data for the local solution slice. -/
def HilbertDeformation.ofCompactRemainders
    (gauge : G →L[𝕜] E) (residual : E →L[𝕜] F)
    (complex : ∀ ξ, residual (gauge ξ) = 0)
    (J₀ : G →L[𝕜] V₀) (J₁ : F →L[𝕜] V₁)
    (gauge_injective : Function.Injective gauge) (adjoint_injective : Function.Injective residual.adjoint)
    (gauge_compact : IsCompactOperator J₀) (adjoint_compact : IsCompactOperator J₁)
    {C₀ C₁ : NNReal}
    (gauge_estimate : ∀ ξ, ‖ξ‖ ≤ C₀ * (‖gauge ξ‖ + ‖J₀ ξ‖))
    (adjoint_estimate : ∀ z, ‖z‖ ≤ C₁ * (‖residual.adjoint z‖ + ‖J₁ z‖)) :
    HilbertDeformation (𝕜 := 𝕜) G E F :=
  HilbertDeformation.ofEstimates gauge residual complex
    (exists_lowerBound_of_compactRemainder gauge J₀ gauge_injective gauge_compact gauge_estimate).choose_spec
    (exists_lowerBound_of_compactRemainder residual.adjoint J₁ adjoint_injective adjoint_compact
      adjoint_estimate).choose_spec

section FiniteDimensionalHarmonic

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [CompleteSpace L]

omit [CompleteSpace F] in
/-- An elliptic estimate for the first-degree operator
`(gauge†, residual)` yields a finite-dimensional harmonic slice. -/
theorem HilbertDeformation.finiteDimensional_harmonic_of_compactRemainder
    (D : HilbertDeformation (𝕜 := 𝕜) L E F) (J : E →L[𝕜] V₀)
    (compact : IsCompactOperator J) {C : NNReal}
    (estimate : ∀ v, ‖v‖ ≤ C * (‖D.gauge.adjoint v‖ + ‖D.residual v‖ + ‖J v‖)) :
    FiniteDimensional 𝕜 D.Harmonic := by
  apply finiteDimensional_of_compact_bound (J.comp D.harmonicInclusion)
    (compact.comp_clm D.harmonicInclusion)
  intro u
  let v := D.harmonicInclusion u
  have hz : D.residual v = 0 := u.val.property
  have ortho := (D.mem_harmonic_iff.mp u.property)
  have hg : D.gauge.adjoint v = 0 := by
    apply (@inner_self_eq_zero 𝕜 L _ _ _ (D.gauge.adjoint v)).mp
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact ortho (D.gauge.adjoint v)
  change ‖u‖ ≤ C * ‖J v‖
  simpa only [hg,hz,norm_zero,zero_add] using! estimate v

end FiniteDimensionalHarmonic

end NonlinearHodge.PaperGeometry.HitchinSlice
