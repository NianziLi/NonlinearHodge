import NonlinearBKNMorphism.Analysis.Schwarz.Relative
import NonlinearBKNMorphism.Analysis.Bochner.Energy

/-!
# Integrated Royden and sectional Milnor–Wood bounds

The measure is the volume ω_S^n. We use the project's contraction definition
of degree and the vertical component of the differential, in a unitary frame.
The curve specialization takes the hyperbolic volume as a Gauss–Bonnet input.
-/

noncomputable section

open MeasureTheory
open scoped Manifold

namespace NonlinearBKNMorphism.Schwarz

variable {M E V : Type*} {n : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (B : M → Module.Basis (Fin n) ℂ E) (v : M → Fin n → V)

/-- The pullback in a flat chart: the vertical derivative sends eᵢ to vᵢ. -/
def pulledForm (p : M) (x y : E) : ℝ :=
  let A := (B p).constr ℂ (v p)
  (inner ℂ (A x) (A y)).im

theorem pulled_trace (p : M) :
    Bochner.contraction (B p) (pulledForm B v p) = energy v p := by
  unfold Bochner.contraction pulledForm energy
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, Module.Basis.constr_basis, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [sq]

variable [MeasurableSpace M] (ν : Measure M)

theorem degree_energy (hn : 0 < n) :
    (n : ℝ) * Bochner.degree ν B (pulledForm B v) = ∫ p, energy v p ∂ν := by
  rw [Bochner.scale_degree ν hn]
  simp_rw [pulled_trace]


/-- The sectional Toledo number in complex dimension one. -/
def toledo (b : M → Module.Basis (Fin 1) ℂ E) (ω : M → E → E → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Bochner.degree ν b ω

theorem toledo_neg (b : M → Module.Basis (Fin 1) ℂ E) (ω : M → E → E → ℝ) :
    toledo ν b (-ω) = -toledo ν b ω := by
  simp [toledo, Bochner.degree, Bochner.contraction, integral_neg]

variable [TopologicalSpace M] [OpensMeasurableSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 2 M] [CompactSpace M] [IsFiniteMeasure ν]
  {grad base : M → ℝ} {μ κ : ℝ}

/-- The integrated part of Theorem 3.21. -/
theorem integratedRoyden (T : M → KahlerTensor V) (hn : 0 < n)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (energy v))
    (hLu : ChernLu B v grad base (fun p x y => -(T p).K x y))
    (hg : ∀ p, 0 ≤ grad p) (hm : 0 ≤ μ) (hb : ∀ p, -μ * energy v p ≤ base p)
    (hk : 0 < κ) (hf : ∀ p x, κ * ‖x‖ ^ 4 ≤ (T p).K x x)
    {d : ℕ} (hd : 0 < d)
    (hr : ∀ p, Module.finrank ℂ (Submodule.span ℂ (Set.range (v p))) ≤ d) :
    (∫ p, energy v p ∂ν) ≤ μ * d / (κ * (d + 1)) * ν.real Set.univ ∧
    0 ≤ Bochner.degree ν B (pulledForm B v) ∧
    Bochner.degree ν B (pulledForm B v) ≤ μ * d / (κ * n * (d + 1)) * ν.real Set.univ := by
  have hpt := relativeYauRoyden B v T (.inl inferInstance) he hLu hg hm hb hk hf hd hr
  have hi : Integrable (energy v) ν := by
    refine (integrable_const (μ := ν) (μ * d / (κ * (d + 1)))).mono
      he.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (energy_nonneg v p), Real.norm_eq_abs]
    exact (hpt p).1.trans (le_abs_self _)
  have h := integral_mono hi (integrable_const _) (fun p => (hpt p).1)
  rw [integral_const, smul_eq_mul, mul_comm] at h
  have hn' : (0 : ℝ) < n := by positivity
  refine ⟨h, ?_, ?_⟩
  · apply nonneg_of_mul_nonneg_right _ hn'
    rw [degree_energy B v ν hn]
    exact integral_nonneg (energy_nonneg v)
  · rw [← mul_le_mul_iff_right₀ hn', degree_energy B v ν hn]
    convert h using 1
    field_simp

/-- Corollary 3.23 with the hyperbolic Gauss–Bonnet area assumption. The
second pair of inequalities uses the conjugate target, whose Kähler form
has the opposite sign. -/
theorem sectionalMilnorWood (b : M → Module.Basis (Fin 1) ℂ E) (w : M → Fin 1 → V)
    (T : M → KahlerTensor V) {g : ℕ} (hvol : ν.real Set.univ = 4 * Real.pi * (g - 1))
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (energy w))
    (hLu : ChernLu b w grad base (fun p x y => -(T p).K x y))
    (hg : ∀ p, 0 ≤ grad p) (hb : ∀ p, -energy w p ≤ base p)
    (hk : 0 < κ) (hf : ∀ p x, κ * ‖x‖ ^ 4 ≤ (T p).K x x) :
    (0 ≤ toledo ν b (pulledForm b w) ∧ toledo ν b (pulledForm b w) ≤ (g - 1) / κ) ∧
    (-((g - 1) / κ) ≤ toledo ν b (-pulledForm b w) ∧ toledo ν b (-pulledForm b w) ≤ 0) := by
  have hr (p : M) : Module.finrank ℂ (Submodule.span ℂ (Set.range (w p))) ≤ 1 := by
    classical
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    simpa only [Fintype.card_fin] using Fintype.card_range_le (w p)
  obtain ⟨_, hn, h⟩ := integratedRoyden b w ν T (by decide) he hLu hg
    (μ := 1) (by norm_num) (fun p => by simpa using hb p) hk hf (d := 1) (by decide) hr
  rw [hvol] at h
  have hlo : 0 ≤ toledo ν b (pulledForm b w) := by unfold toledo; positivity
  have hup : toledo ν b (pulledForm b w) ≤ (g - 1) / κ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    unfold toledo
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    norm_num
    field_simp
    ring
  rw [toledo_neg]
  exact ⟨⟨hlo, hup⟩, neg_le_neg hup, neg_nonpos.mpr hlo⟩

end NonlinearBKNMorphism.Schwarz
