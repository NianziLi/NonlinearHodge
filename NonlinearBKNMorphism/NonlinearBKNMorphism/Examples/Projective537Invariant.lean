import NonlinearBKNMorphism.Examples.Projective537Degree

/-!
# §5.37 – arbitrary unitary-invariant projective volumes

The argument works for any unitary-invariant probability on the space of
lines. It does not require a chosen realization by a measure on vectors.
In particular one can vary the projective measure with the base chart.
-/

noncomputable section

namespace NonlinearBKNMorphism.Subbundles.Projective537

open MeasureTheory InnerProductSpace
open scoped LinearAlgebra.Projectivization InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace (ℙ ℂ E)]

def unitaryInvariant (μ : Measure (ℙ ℂ E)) : Prop :=
  ∀ U : E ≃ₗᵢ[ℂ] E,
    MeasurePreserving (Projectivization.map U.toLinearEquiv.toLinearMap U.injective) μ μ

variable [FiniteDimensional ℂ E] [BorelSpace (ℙ ℂ E)]
    (μ : Measure (ℙ ℂ E)) [IsProbabilityMeasure μ]

theorem fs_invariant [MeasurableSpace E] [BorelSpace E] :
    unitaryInvariant (fs E) := fun U => invariant_fs U

theorem integrable_quotient (T : E →ₗ[ℂ] E) : Integrable (rayleigh T) μ := by
  let K := T.toContinuousLinearMap
  refine (integrable_const ‖K‖).mono' (continuous_rayleigh T).aestronglyMeasurable ?_
  filter_upwards with p
  have hp := norm_pos_iff.mpr p.rep_ne_zero
  rw [rayleigh, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ‖p.rep‖ * ‖K p.rep‖ := norm_inner_le_norm _ _
    _ ≤ ‖p.rep‖ * (‖K‖ * ‖p.rep‖) :=
      mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

/-- Entries of the tautological rank-one projector. -/
def entry (v w : E) : ℙ ℂ E → ℂ := rayleigh (rankOne ℂ v w).toLinearMap

omit [FiniteDimensional ℂ E] [BorelSpace (ℙ ℂ E)] [MeasurableSpace (ℙ ℂ E)] in
theorem entry_mk (v w z : E) (hz : z ≠ 0) :
    entry v w (Projectivization.mk ℂ z hz) =
      ⟪z,v⟫_ℂ * ⟪w,z⟫_ℂ / (‖z‖ : ℂ)^2 := by
  rw [entry, rayleigh_mk, ContinuousLinearMap.coe_coe, rankOne_apply, inner_smul_right,
    mul_comm]

omit [FiniteDimensional ℂ E] [BorelSpace (ℙ ℂ E)] [MeasurableSpace (ℙ ℂ E)] in
theorem entry_eval (v w : E) (p : ℙ ℂ E) :
    entry v w p = ⟪p.rep,v⟫_ℂ * ⟪w,p.rep⟫_ℂ / (‖p.rep‖ : ℂ)^2 := by
  simpa only [Projectivization.mk_rep] using entry_mk v w p.rep p.rep_ne_zero

theorem integrable_entry (v w : E) : Integrable (entry v w) μ :=
  integrable_quotient μ _

variable {μ} (hμ : unitaryInvariant μ)
include hμ

omit [IsProbabilityMeasure μ] in
theorem integral_unitary (U : E ≃ₗᵢ[ℂ] E) (v w : E) :
    (∫ p, entry (U v) (U w) p ∂μ) = ∫ p, entry v w p ∂μ := by
  have hc : Continuous (entry (U v) (U w)) := continuous_rayleigh _
  have he := integral_map (μ := μ) (hμ U).measurable.aemeasurable hc.aestronglyMeasurable
  rw [(hμ U).map_eq] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with p
  induction p using Projectivization.ind with
  | h z hz =>
    rw [Projectivization.map_mk, entry_mk, entry_mk]
    change ⟪U z, U v⟫_ℂ * ⟪U w, U z⟫_ℂ / (‖U z‖ : ℂ)^2 = _
    rw [U.inner_map_map, U.inner_map_map, U.norm_map]

omit [IsProbabilityMeasure μ] in
theorem integral_orthogonal {v w : E} (h : ⟪v,w⟫_ℂ = 0) :
    (∫ p, entry v w p ∂μ) = 0 := by
  have e := integral_unitary hμ (ℂ ∙ v).reflection v w
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v),
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)] at e
  have hneg (p : ℙ ℂ E) : entry v (-w) p = -(entry v w p) := by
    rw [entry_eval, entry_eval, inner_neg_left, mul_neg, neg_div]
  simp only [hneg, integral_neg] at e
  exact neg_eq_self.mp e

variable {r : ℕ}

theorem integral_diagonal (b : OrthonormalBasis (Fin r) ℂ E) (i : Fin r) :
    (∫ p, entry (b i) (b i) p ∂μ) = (r : ℂ)⁻¹ := by
  have same (j : Fin r) : (∫ p, entry (b j) (b j) p ∂μ) = ∫ p, entry (b i) (b i) p ∂μ := by
    simpa only [OrthonormalBasis.equiv_apply_basis, Equiv.swap_apply_left]
      using integral_unitary hμ (b.equiv b (Equiv.swap i j)) (b i) (b i)
  have hsum (p : ℙ ℂ E) : ∑ j, entry (b j) (b j) p = 1 := by
    simp only [entry_eval, ← Finset.sum_div, b.sum_inner_mul_inner, inner_self_eq_norm_sq_to_K]
    change (‖p.rep‖ : ℂ)^2 / (‖p.rep‖ : ℂ)^2 = 1
    exact div_self (pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr p.rep_ne_zero))
  have total : ∑ j, (∫ p, entry (b j) (b j) p ∂μ) = 1 := by
    rw [← integral_finsetSum _ (fun j _ => integrable_entry μ (b j) (b j))]
    simp [hsum]
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  exact eq_inv_of_mul_eq_one_right total

theorem integral_entry (b : OrthonormalBasis (Fin r) ℂ E) (v : E) (i : Fin r) :
    (∫ p, entry v (b i) p ∂μ) = ⟪b i,v⟫_ℂ * (r : ℂ)⁻¹ := by
  have he (p : ℙ ℂ E) : entry v (b i) p = ∑ j, ⟪b j,v⟫_ℂ * entry (b j) (b i) p := by
    simp only [entry_eval]
    rw [← b.sum_inner_mul_inner p.rep v, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (integrable_entry μ (b j) (b i)).const_mul ⟪b j,v⟫_ℂ)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single i, integral_diagonal hμ]
  · intro j _ h
    rw [integral_orthogonal hμ (b.inner_eq_zero h), mul_zero]
  · simp

theorem invariant_trace (T : E →ₗ[ℂ] E) :
    (∫ p, rayleigh T p ∂μ) = LinearMap.trace ℂ E T / Module.finrank ℂ E := by
  let b := stdOrthonormalBasis ℂ E
  have he (p : ℙ ℂ E) : rayleigh T p = ∑ i, entry (T (b i)) (b i) p := by
    simp only [entry_eval, rayleigh, ← Finset.sum_div]
    have e := congrArg (fun v => ⟪p.rep, T v⟫_ℂ) (b.sum_repr' p.rep)
    simp only [map_sum, inner_sum, map_smul, inner_smul_right] at e
    rw [← e]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_entry μ (T (b i)) (b i)),
    LinearMap.trace_eq_sum_inner T b, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => integral_entry hμ b _ _

theorem invariant_chern (T : E →ₗ[ℂ] E) :
    (∫ p, (rayleigh T p).im / (2 * Real.pi) ∂μ) =
      (LinearMap.trace ℂ E T).im / (2 * Real.pi) / Module.finrank ℂ E := by
  have h : (∫ p, (rayleigh T p).im ∂μ) = (∫ p, rayleigh T p ∂μ).im :=
    integral_im (integrable_quotient μ T)
  rw [integral_div, h, invariant_trace hμ, div_eq_mul_inv (LinearMap.trace ℂ E T), Complex.mul_im]
  simp
  ring

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [MeasurableSpace (ℙ ℂ F)] [BorelSpace (ℙ ℂ F)]
    {ν : Measure (ℙ ℂ F)} [IsProbabilityMeasure ν]

theorem invariant_line (A : Gauge B E) {x : B} (h : DifferentiableAt ℝ A x) (a b : B) :
    (∫ p, lineForm A x a b p ∂μ) = -firstChern A x a b / Module.finrank ℂ E := by
  simp_rw [lineForm_eq A h]
  rw [invariant_chern hμ, firstChern]
  ring

theorem invariant_subbundle (hν : unitaryInvariant ν) (A : Gauge B E) (j : F →ₗᵢ[ℂ] E)
    {x : B} (h : DifferentiableAt ℝ A x) (a b : B) :
    (∫ p, (includedForm A j x a b p - ∫ q, lineForm A x a b q ∂μ) ∂ν) =
      firstChern A x a b / Module.finrank ℂ E -
      firstChern (induced A j) x a b / Module.finrank ℂ F := by
  have hi : Integrable (lineForm (induced A j) x a b) ν := by
    have he : lineForm (induced A j) x a b = fun p =>
        (rayleigh (curvature (induced A j) x a b).toLinearMap p).im / (2 * Real.pi) :=
      funext (lineForm_eq _ (induced_differentiable A j h) a b)
    rw [he]
    exact (integrable_quotient ν _).im.div_const _
  simp_rw [includedForm_eq A j h]
  rw [integral_sub hi (integrable_const _), invariant_line hν _ (induced_differentiable A j h),
    invariant_line hμ _ h, integral_const]
  simp
  ring

omit hμ in
/-- The projective formula for arbitrary normalized invariant volumes,
which may be chosen independently on each fiber. -/
theorem degree_invariant {S : Type*} [MeasurableSpace S]
    [Module ℂ B] {n : ℕ} (δ : Measure S) (e : S → Module.Basis (Fin n) ℂ B)
    (D : S → Gauge B E) (i : S → F →ₗᵢ[ℂ] E)
    (P : S → Measure (ℙ ℂ E)) (Q : S → Measure (ℙ ℂ F))
    [∀ s, IsProbabilityMeasure (P s)] [∀ s, IsProbabilityMeasure (Q s)]
    (hp : ∀ s, unitaryInvariant (P s)) (hq : ∀ s, unitaryInvariant (Q s))
    (h : ∀ s, DifferentiableAt ℝ (D s) 0)
    (hE : Integrable (fun s => Bochner.contraction (e s) (firstChern (D s) 0)) δ)
    (hF : Integrable (fun s => Bochner.contraction (e s)
      (firstChern (induced (D s) (i s)) 0)) δ) :
    Bochner.degree δ e (fun s a b => ∫ p, (includedForm (D s) (i s) 0 a b p -
        ∫ q, lineForm (D s) 0 a b q ∂P s) ∂Q s) =
      Bochner.degree δ e (fun s => firstChern (D s) 0) / Module.finrank ℂ E -
      Bochner.degree δ e (fun s => firstChern (induced (D s) (i s)) 0) / Module.finrank ℂ F := by
  have he (s : S) : Bochner.contraction (e s) (fun a b => ∫ p, (includedForm (D s) (i s) 0 a b p -
        ∫ q, lineForm (D s) 0 a b q ∂P s) ∂Q s) =
      Bochner.contraction (e s) (firstChern (D s) 0) / Module.finrank ℂ E -
      Bochner.contraction (e s) (firstChern (induced (D s) (i s)) 0) /
        Module.finrank ℂ F := by
    simp only [Bochner.contraction, invariant_subbundle (hp s) (hq s) (D s) (i s) (h s),
      Finset.sum_sub_distrib, Finset.sum_div]
  simp only [Bochner.degree, he, integral_div]
  rw [integral_sub (hE.div_const _) (hF.div_const _), integral_div, integral_div]
  ring
end NonlinearBKNMorphism.Subbundles.Projective537
