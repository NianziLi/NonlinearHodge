import NonlinearBKNMorphism.Geometry.Subbundles.Projective
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Projectivized subbundles, §5.37 – integration over the projective fiber

We use the normalized Fubini–Study measure in its Hopf description,
the pushforward of normalized spherical measure to the space of complex lines.
The first moment of the orthogonal projector is computed by unitary
invariance and Parseval. No spectral condition on the curvature is needed.
-/

noncomputable section

namespace NonlinearBKNMorphism.Subbundles.Projective537

open MeasureTheory Set Metric
open scoped LinearAlgebra.Projectivization InnerProductSpace ENNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

def hopf (x : Sphere E) : ℙ ℂ E :=
  Projectivization.mk ℂ x.val (by
    have h : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    exact norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero))

theorem continuous_hopf : Continuous (hopf (E := E)) :=
  Projectivization.continuous_mk continuous_subtype_val (fun x =>
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.property]; exact one_ne_zero))

def action (U : E ≃ₗᵢ[ℂ] E) : Sphere E ≃ₜ Sphere E :=
  U.toHomeomorph.subtype (by intro x; simp)

local instance realInner : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

local instance finiteReal : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E

/-- Normalized spherical measure before dividing by the circle action. -/
def directions (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] : Measure (Sphere E) :=
  let μ := (volume : Measure E).toSphere
  (μ univ)⁻¹ • μ

instance [Nontrivial E] : IsProbabilityMeasure (directions E) := by
  constructor
  let μ := (volume : Measure E).toSphere
  change ((μ univ)⁻¹ • μ) univ = 1
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp
    (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cone_action (U : E ≃ₗᵢ[ℂ] E) (s : Set (Sphere E)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (action U ⁻¹' s)) =
      U ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  let V : E ≃ₗ[ℝ] E := U.toLinearEquiv.restrictScalars ℝ
  ext x
  constructor
  · rintro ⟨a, ha, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨a, ha, U z, ⟨action U z, hz, rfl⟩, (V.map_smul a z).symm⟩
  · rintro ⟨a, ha, _, ⟨z, hz, rfl⟩, e⟩
    refine ⟨a, ha, U.symm z, ⟨action U.symm z, ?_, rfl⟩, ?_⟩
    · have h : action U (action U.symm z) = z := Subtype.ext (U.apply_symm_apply z)
      exact show action U (action U.symm z) ∈ s by rwa [h]
    · apply V.injective
      rw [V.map_smul]
      change a • U (U.symm z) = U x
      rwa [U.apply_symm_apply]

theorem invariant (U : E ≃ₗᵢ[ℂ] E) :
    MeasurePreserving (action U) (directions E) (directions E) := by
  let V : E ≃ₗᵢ[ℝ] E := ⟨U.toLinearEquiv.restrictScalars ℝ, U.norm_map⟩
  suffices h : MeasurePreserving (action U) (volume : Measure E).toSphere
      (volume : Measure E).toSphere from h.smul_measure _
  refine ⟨(action U).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (action U).measurable hs,
    Measure.toSphere_apply' _ ((action U).measurable hs),
    Measure.toSphere_apply' _ hs, cone_action]
  exact congrArg (_ * ·) (V.measurePreserving.measure_preimage_emb
    V.toHomeomorph.measurableEmbedding _)


/-- Matrix entries of the rank one projector averaged over unit directions. -/
def moment (v w : E) : ℂ :=
  ∫ z : Sphere E, ⟪z.val, v⟫_ℂ * ⟪w, z.val⟫_ℂ ∂directions E

theorem moment_unitary (U : E ≃ₗᵢ[ℂ] E) (v w : E) :
    moment (U v) (U w) = moment v w := by
  unfold moment
  rw [← (invariant U).integral_comp (action U).measurableEmbedding]
  simp only [show ∀ z : Sphere E, (action U z).val = U z from fun _ => rfl,
    U.inner_map_map]

theorem moment_orthogonal {v w : E} (h : ⟪v, w⟫_ℂ = 0) :
    moment v w = 0 := by
  have e := moment_unitary (ℂ ∙ v).reflection v w
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v),
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)] at e
  unfold moment at *
  simp only [inner_neg_left, mul_neg, integral_neg] at e
  exact neg_eq_self.mp e

variable [Nontrivial E] {r : ℕ}

theorem moment_diagonal (b : OrthonormalBasis (Fin r) ℂ E) (i : Fin r) :
    moment (b i) (b i) = (r : ℂ)⁻¹ := by
  have same (j : Fin r) : moment (b j) (b j) = moment (b i) (b i) := by
    simpa only [OrthonormalBasis.equiv_apply_basis, Equiv.swap_apply_left]
      using moment_unitary (b.equiv b (Equiv.swap i j)) (b i) (b i)
  have total : ∑ j, moment (b j) (b j) = 1 := by
    unfold moment
    rw [← integral_finsetSum]
    · simp_rw [b.sum_inner_mul_inner, inner_self_eq_norm_sq_to_K,
        show ∀ z : Sphere E, ‖z.val‖ = 1 from fun z => mem_sphere_zero_iff_norm.mp z.property]
      simp
    · exact fun j _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  exact eq_inv_of_mul_eq_one_right total

theorem moment_basis (b : OrthonormalBasis (Fin r) ℂ E) (v : E) (i : Fin r) :
    moment v (b i) = ⟪b i, v⟫_ℂ * (r : ℂ)⁻¹ := by
  calc
    _ = ∫ z : Sphere E, ∑ j, ⟪b j, v⟫_ℂ *
        (⟪z.val, b j⟫_ℂ * ⟪b i, z.val⟫_ℂ) ∂directions E := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← b.sum_inner_mul_inner z.val v, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, ⟪b j, v⟫_ℂ * moment (b j) (b i) := by
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl (fun j _ => integral_const_mul _ _)
      · exact fun j _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _)
    _ = _ := by
      rw [Finset.sum_eq_single i, moment_diagonal]
      · intro j _ h
        rw [moment_orthogonal (b.inner_eq_zero h), mul_zero]
      · simp

theorem sphere_trace (T : E →ₗ[ℂ] E) (b : OrthonormalBasis (Fin r) ℂ E) :
    (∫ z : Sphere E, ⟪z.val, T z.val⟫_ℂ ∂directions E) =
      LinearMap.trace ℂ E T / r := by
  have eq (z : Sphere E) : ⟪z.val, T z.val⟫_ℂ =
      ∑ i, ⟪z.val, T (b i)⟫_ℂ * ⟪b i, z.val⟫_ℂ := by
    have h := congrArg (fun v => ⟪z.val, T v⟫_ℂ) (b.sum_repr' z.val)
    simp only [map_sum, inner_sum, map_smul, inner_smul_right] at h
    exact h.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  simp_rw [eq]
  rw [integral_finsetSum]
  · rw [LinearMap.trace_eq_sum_inner T b, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => moment_basis b (T (b i)) i
  · exact fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)

section Lines

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The scalar endomorphism of a line obtained by orthogonal compression. -/
def rayleigh (T : E →ₗ[ℂ] E) (p : ℙ ℂ E) : ℂ :=
  ⟪p.rep, T p.rep⟫_ℂ / (‖p.rep‖ : ℂ)^2

omit [FiniteDimensional ℂ E] in
theorem rayleigh_mk (T : E →ₗ[ℂ] E) (v : E) (hv : v ≠ 0) :
    rayleigh T (Projectivization.mk ℂ v hv) = ⟪v, T v⟫_ℂ / (‖v‖ : ℂ)^2 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have h : (‖(a : ℂ)‖ : ℂ)^2 ≠ 0 := pow_ne_zero _ (by
    exact_mod_cast norm_ne_zero_iff.mpr a.ne_zero)
  rw [rayleigh, ← ha, Units.smul_def, map_smul, inner_smul_left, inner_smul_right,
    norm_smul, Complex.ofReal_mul, mul_pow, ← mul_assoc, mul_comm _ (a : ℂ), RCLike.mul_conj]
  exact mul_div_mul_left _ _ h

theorem continuous_rayleigh (T : E →ₗ[ℂ] E) : Continuous (rayleigh T) := by
  apply Projectivization.continuous_iff.mpr
  simp only [Function.comp_def, Projectivization.mk'_eq_mk, rayleigh_mk]
  have h₁ : Continuous (fun v : {x : E // x ≠ 0} => ⟪v.val, T v.val⟫_ℂ) :=
    continuous_subtype_val.inner (T.continuous_of_finiteDimensional.comp continuous_subtype_val)
  have h₂ : Continuous (fun v : {x : E // x ≠ 0} => (‖v.val‖ : ℂ)^2) := by fun_prop
  apply h₁.div h₂
  intro v
  exact pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr v.property)

end Lines

variable [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)]

/-- Normalized Fubini–Study probability on the projectivization of lines. -/
def fs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (ℙ ℂ E)] : Measure (ℙ ℂ E) :=
  (directions E).map hopf

instance : IsProbabilityMeasure (fs E) := by
  constructor
  rw [fs, Measure.map_apply continuous_hopf.measurable MeasurableSet.univ]
  simp

theorem integrable_rayleigh (T : E →ₗ[ℂ] E) : Integrable (rayleigh T) (fs E) := by
  apply (integrable_map_measure (continuous_rayleigh T).aestronglyMeasurable
    continuous_hopf.measurable.aemeasurable).mpr
  exact ((continuous_rayleigh T).comp continuous_hopf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The exact relative integral, including the rank-one case. -/
theorem projective_trace (T : E →ₗ[ℂ] E) :
    (∫ p, rayleigh T p ∂fs E) = LinearMap.trace ℂ E T / Module.finrank ℂ E := by
  rw [fs, integral_map continuous_hopf.measurable.aemeasurable
      (continuous_rayleigh T).aestronglyMeasurable, ← sphere_trace T (stdOrthonormalBasis ℂ E)]
  apply integral_congr_ae
  filter_upwards with z
  rw [hopf, rayleigh_mk, mem_sphere_zero_iff_norm.mp z.property]
  simp


omit [Nontrivial E] in
theorem invariant_fs (U : E ≃ₗᵢ[ℂ] E) :
    MeasurePreserving (Projectivization.map U.toLinearEquiv.toLinearMap U.injective)
      (fs E) (fs E) := by
  have hm : Measurable (Projectivization.map U.toLinearEquiv.toLinearMap U.injective) :=
    (Projectivization.continuous_map U.injective U.continuous).measurable
  refine ⟨hm, ?_⟩
  rw [fs, Measure.map_map hm continuous_hopf.measurable]
  have he : Projectivization.map U.toLinearEquiv.toLinearMap U.injective ∘ hopf =
      hopf ∘ action U := by
    funext z
    rfl
  rw [he, ← Measure.map_map continuous_hopf.measurable (action U).measurable, (invariant U).map_eq]

/-- The real first Chern normalization of the curvature of the dual line. -/
theorem projective_chern (T : E →ₗ[ℂ] E) :
    (∫ p, (rayleigh T p).im / (2 * Real.pi) ∂fs E) =
      (LinearMap.trace ℂ E T).im / (2 * Real.pi) / Module.finrank ℂ E := by
  have h : (∫ p, (rayleigh T p).im ∂fs E) = (∫ p, rayleigh T p ∂fs E).im :=
    integral_im (integrable_rayleigh T)
  rw [integral_div, h, projective_trace, div_eq_mul_inv (LinearMap.trace ℂ E T), Complex.mul_im]
  simp
  ring

end NonlinearBKNMorphism.Subbundles.Projective537
