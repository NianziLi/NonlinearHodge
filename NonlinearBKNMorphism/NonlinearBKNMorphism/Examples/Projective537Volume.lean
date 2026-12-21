import NonlinearBKNMorphism.Examples.Projective537Density
import NonlinearBKNMorphism.Examples.Projective537Invariant

/-!
# §5.37 – the affine Fubini–Study volume and its degree

The explicit density on the standard chart gives a probability on the
space of lines. The Gaussian calculation proves independence of the
unitary frame, hence invariance under every projective unitary map.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537.Affine

open MeasureTheory Set
open scoped ENNReal LinearAlgebra.Projectivization

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Chart parametrization z ↦ [1:z] in a chosen unitary frame. -/
def point (e : Ambient k ≃ₗᵢ[ℂ] E) (z : Model k) : ℙ ℂ E :=
  Projectivization.mk ℂ (e (representative z))
    ((map_ne_zero_iff e e.injective).mpr (representative_ne_zero z))

theorem continuous_point (e : Ambient k ≃ₗᵢ[ℂ] E) : Continuous (point e) :=
  Projectivization.continuous_mk (e.continuous.comp continuous_representative)
    (fun z => (map_ne_zero_iff e e.injective).mpr (representative_ne_zero z))

variable [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)]

/-- Fubini–Study measure defined by its full-measure affine chart. -/
def fsVolume (e : Ambient k ≃ₗᵢ[ℂ] E) : Measure (ℙ ℂ E) :=
  (affineVolume k).map (point e)

instance (e : Ambient k ≃ₗᵢ[ℂ] E) : IsProbabilityMeasure (fsVolume e) := by
  constructor
  rw [fsVolume, Measure.map_apply (continuous_point e).measurable MeasurableSet.univ]
  simp

open Classical in
private def homogeneous (e : Ambient k ≃ₗᵢ[ℂ] E) (f : ℙ ℂ E → ℝ≥0∞) (x : Ambient k) :
    ℝ≥0∞ :=
  if h : x ≠ 0 then f (Projectivization.mk ℂ (e x) ((map_ne_zero_iff e e.injective).mpr h))
    else 0

private theorem measurable_homogeneous (e : Ambient k ≃ₗᵢ[ℂ] E)
    {f : ℙ ℂ E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (homogeneous e f) := by
  apply measurable_of_measurable_on_compl_singleton 0
  have he : ({x : Ambient k | x ≠ 0}.domRestrict (homogeneous e f)) = f ∘
      (fun x : {x : Ambient k // x ≠ 0} =>
        Projectivization.mk ℂ (e x.val) ((map_ne_zero_iff e e.injective).mpr x.property)) := by
    funext x
    change homogeneous e f x.val = _
    rw [homogeneous, dite_eq_left (show x.val ≠ 0 from x.property)]
    rfl
  rw [he]
  exact hf.comp (Projectivization.continuous_mk (e.continuous.comp continuous_subtype_val)
    (fun x => (map_ne_zero_iff e e.injective).mpr x.property)).measurable

omit [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)] in
private theorem homogeneous_point (e : Ambient k ≃ₗᵢ[ℂ] E) (f : ℙ ℂ E → ℝ≥0∞)
    (z : Model k) : homogeneous e f (representative z) = f (point e z) := by
  rw [homogeneous, dite_eq_left (representative_ne_zero z)]
  rfl

omit [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)] in
private theorem homogeneous_scale (e : Ambient k ≃ₗᵢ[ℂ] E) (f : ℙ ℂ E → ℝ≥0∞)
    (a : ℂ) (ha : a ≠ 0) (z : Model k) :
    homogeneous e f (a • representative z) = homogeneous e f (representative z) := by
  rw [homogeneous_point, homogeneous, dite_eq_left (smul_ne_zero ha (representative_ne_zero z))]
  apply congrArg f
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨a, (e.map_smul a (representative z)).symm⟩

private theorem gaussian_formula (e : Ambient k ≃ₗᵢ[ℂ] E)
    {f : ℙ ℂ E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, weight x * homogeneous e f x) =
      ENNReal.ofReal (Real.pi ^ (k+1)) * ∫⁻ p, f p ∂fsVolume e := by
  rw [gaussian_homogeneous (measurable_homogeneous e hf) (homogeneous_scale e f),
    fsVolume, lintegral_map hf (continuous_point e).measurable,
    lintegral_affineVolume (fun z => f (point e z)) (hf.comp (continuous_point e).measurable)]
  simp only [homogeneous_point]

theorem fsVolume_independent (e d : Ambient k ≃ₗᵢ[ℂ] E) :
    fsVolume e = fsVolume d := by
  let U := e.trans d.symm
  let R : Ambient k ≃ₗᵢ[ℝ] Ambient k := ⟨U.toLinearEquiv.restrictScalars ℝ, U.norm_map⟩
  apply Measure.ext_of_lintegral
  intro f hf
  apply ENNReal.mul_right_inj (gaussian_const_ne k) ENNReal.ofReal_ne_top |>.mp
  rw [← gaussian_formula e hf, ← gaussian_formula d hf]
  have he : (∫⁻ x, weight (R x) * homogeneous d f (R x)) = ∫⁻ y, weight y * homogeneous d f y :=
    R.measurePreserving.lintegral_comp (measurable_weight.mul (measurable_homogeneous d hf))
  rw [← he]
  apply lintegral_congr
  intro x
  rw [weight, weight, R.norm_map]
  congr 1
  by_cases hx : x = 0
  · rw [hx, map_zero]
    simp [homogeneous]
  rw [homogeneous, homogeneous, dite_eq_left hx, dite_eq_left ((map_ne_zero_iff R R.injective).mpr hx)]
  congr 2
  exact (d.apply_symm_apply (e x)).symm

theorem fsVolume_invariant (e : Ambient k ≃ₗᵢ[ℂ] E) :
    unitaryInvariant (fsVolume e) := by
  intro U
  have hm : Measurable (Projectivization.map U.toLinearEquiv.toLinearMap U.injective) :=
    (Projectivization.continuous_map U.injective U.continuous).measurable
  refine ⟨hm, ?_⟩
  rw [fsVolume, Measure.map_map hm (continuous_point e).measurable]
  exact fsVolume_independent (e.trans U) e

theorem ambient_finrank (k : ℕ) : Module.finrank ℂ (Ambient k) = k+1 := by
  rw [(WithLp.linearEquiv 2 ℂ (ℂ × Model k)).finrank_eq, Module.finrank_prod]
  simp [Model, add_comm]

variable [FiniteDimensional ℂ E]

/-- A unitary affine chart always exists when the complex rank is k+1. -/
def frame (h : Module.finrank ℂ E = k+1) : Ambient k ≃ₗᵢ[ℂ] E :=
  (stdOrthonormalBasis ℂ (Ambient k)).equiv (stdOrthonormalBasis ℂ E)
    (finCongr ((ambient_finrank k).trans h.symm))

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [MeasurableSpace (ℙ ℂ F)] [BorelSpace (ℙ ℂ F)]

/-- Proposition 5.37 with the concrete Fubini–Study volumes of the two
projective spaces. No normalization or symmetry hypothesis is required. -/
theorem degree {S : Type*} [MeasurableSpace S] [Module ℂ B] {n l : ℕ}
    (δ : Measure S) (e : S → Module.Basis (Fin n) ℂ B)
    (D : S → Gauge B E) (i : S → F →ₗᵢ[ℂ] E)
    (b : S → Ambient l ≃ₗᵢ[ℂ] E) (c : S → Ambient k ≃ₗᵢ[ℂ] F)
    (h : ∀ s, DifferentiableAt ℝ (D s) 0)
    (hE : Integrable (fun s => Bochner.contraction (e s) (firstChern (D s) 0)) δ)
    (hF : Integrable (fun s => Bochner.contraction (e s)
      (firstChern (induced (D s) (i s)) 0)) δ) :
    Bochner.degree δ e (fun s a d => ∫ p, (includedForm (D s) (i s) 0 a d p -
        ∫ q, lineForm (D s) 0 a d q ∂fsVolume (b s)) ∂fsVolume (c s)) =
      Bochner.degree δ e (fun s => firstChern (D s) 0) / Module.finrank ℂ E -
      Bochner.degree δ e (fun s => firstChern (induced (D s) (i s)) 0) / Module.finrank ℂ F :=
  degree_invariant δ e D i (fun s => fsVolume (b s)) (fun s => fsVolume (c s))
    (fun s => fsVolume_invariant (b s)) (fun s => fsVolume_invariant (c s)) h hE hF

end NonlinearBKNMorphism.Subbundles.Projective537.Affine
