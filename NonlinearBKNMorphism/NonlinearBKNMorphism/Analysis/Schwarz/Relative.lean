module

public import NonlinearBKNMorphism.Analysis.Schwarz.OmoriYau
public import NonlinearBKNMorphism.Analysis.Schwarz.Royden

/-!
# Pointwise Schwarz and Royden estimates

Use a unitary frame on the target at each point to write the vertical
differential as a tuple v of vectors. The Chern–Lu formula (Lemma 3.16) is
an explicit hypothesis of the estimates below. No global smooth choice
of frames is needed. All quantities involving v are evaluated in these
frames. The form bound is tested on *all* vectors of coefficients in the
unitary basis of the source.
-/

public noncomputable section

open Finset
open scoped Manifold

namespace NonlinearBKNMorphism.Schwarz

variable {M E V ι : Type*} [NormedAddCommGroup V] [Fintype ι]

/-- Squared Hilbert–Schmidt norm of the vertical differential. -/
def energy (v : M → ι → V) (p : M) : ℝ := ∑ i, ‖v p i‖ ^ 2

theorem energy_nonneg (v : M → ι → V) (p : M) : 0 ≤ energy v p := by
  unfold energy; positivity

theorem energy_zero (v : M → ι → V) (p : M) :
    energy v p = 0 ↔ ∀ i, v p i = 0 := by
  simp [energy, sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v p i‖)]

variable [InnerProductSpace ℂ V]

/-- Pointwise bounds for the trace and the pullback Hermitian form. -/
def TraceAndForm (v : M → ι → V) (C : ℝ) : Prop :=
  ∀ p, energy v p ≤ C ∧ ∀ c : ι → ℂ,
    0 ≤ ‖∑ i, c i • v p i‖ ^ 2 ∧ ‖∑ i, c i • v p i‖ ^ 2 ≤ C * ∑ i, ‖c i‖ ^ 2

theorem traceAndForm_of_energy (v : M → ι → V) {C : ℝ} (h : ∀ p, energy v p ≤ C) :
    TraceAndForm v C := by
  intro p
  refine ⟨h p, fun c => ⟨sq_nonneg _, ?_⟩⟩
  have hl := norm_sum_le univ (fun i => c i • v p i)
  simp only [norm_smul] at hl
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖c i‖) (fun i => ‖v p i‖)).trans ?_
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (h p) (by positivity)

/-- Maximum complex rank, computed from the span of the columns. -/
def maxRank (v : M → ι → V) : ℕ :=
  ⨆ p, Module.finrank ℂ (Submodule.span ℂ (Set.range (v p)))

theorem rank_le (v : M → ι → V) (p : M) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (v p))) ≤ maxRank v := by
  classical
  apply le_ciSup (f := fun p => Module.finrank ℂ (Submodule.span ℂ (Set.range (v p)))) _ p
  refine ⟨Fintype.card ι, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (finrank_span_le_card _).trans
    (by rw [Set.toFinset_card]; exact Fintype.card_range_le (v q))

theorem maxRank_eq_zero (v : M → ι → V) : maxRank v = 0 ↔ ∀ p i, v p i = 0 := by
  constructor
  · intro h p i
    have hp := Nat.eq_zero_of_le_zero ((rank_le v p).trans h.le)
    let _ := FiniteDimensional.span_of_finite ℂ (Set.finite_range (v p))
    have hz := finrank_zero_iff_forall_zero.mp hp
      ⟨v p i, Submodule.subset_span (Set.mem_range_self _)⟩
    exact congrArg Subtype.val hz
  · intro h
    have hs (p : M) : Submodule.span ℂ (Set.range (v p)) = ⊥ := by
      refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      simp [h]
    have hz (p : M) : Module.finrank ℂ (Submodule.span ℂ (Set.range (v p))) = 0 := by
      rw [hs p]; simp
    exact Nat.eq_zero_of_le_zero (ciSup_le' fun p => (hz p).le)

variable [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]

/-- Equation (Lap_delusq_flat). Here grad denotes the *squared* norm of
the covariant derivative, base denotes the contracted cotangent curvature
pairing and F is the bisectional curvature of the fibre. -/
def ChernLu (B : M → Module.Basis ι ℂ E) (v : M → ι → V) (grad base : M → ℝ)
    (F : M → V → V → ℝ) : Prop :=
  ∀ p, laplacian B (energy v) p = 2 * grad p + base p -
    2 * ∑ i, ∑ j, F p (v p i) (v p j)

variable [IsManifold 𝓘(ℝ, E) 2 M] (B : M → Module.Basis ι ℂ E) (v : M → ι → V)
  {grad base : M → ℝ} {μ κ : ℝ}

/-- Theorem 3.19 from Lemma 3.16. The zero-curvature-parameter conclusion
says exactly that all columns of the vertical differential vanish. -/
theorem relativeYauSchwarz {F : M → V → V → ℝ}
    (hM : CompactSpace M ∨ OmoriYau B)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (energy v))
    (hLu : ChernLu B v grad base F) (hg : ∀ p, 0 ≤ grad p)
    (hm : 0 ≤ μ) (hb : ∀ p, -μ * energy v p ≤ base p)
    (hk : 0 < κ) (hf : ∀ p x y, κ * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ -2 * F p x y) :
    TraceAndForm v (κ⁻¹ * μ) ∧ (μ = 0 → ∀ p i, v p i = 0) := by
  have hΔ (p : M) :
      -μ * energy v p + κ * energy v p ^ 2 ≤ laplacian B (energy v) p := by
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
      hf p (v p i) (v p j)
    simp only [← mul_sum, ← sum_mul] at h
    rw [hLu p]
    unfold energy at *
    linarith [hg p, hb p]
  have h (p : M) : energy v p ≤ κ⁻¹ * μ := by
    simpa [max_eq_left hm] using quadraticOmoriYau B hk hM he (energy_nonneg v) hΔ p
  refine ⟨traceAndForm_of_energy v h, fun hzero p => (energy_zero v p).mp ?_⟩
  exact le_antisymm (by simpa [hzero] using h p) (energy_nonneg v p)

omit [IsManifold 𝓘(ℝ, E) 2 M] in
/-- Differential inequality for Theorem 3.21 and Corollary 3.22, including
points where the differential has rank zero. -/
theorem roydenDifferential (T : M → KahlerTensor V)
    (hLu : ChernLu B v grad base (fun p x y => -(T p).K x y))
    (hg : ∀ p, 0 ≤ grad p) (hk : 0 ≤ κ)
    (hf : ∀ p x, κ * ‖x‖ ^ 4 ≤ (T p).K x x)
    {d : ℕ} (hd : 0 < d)
    (hr : ∀ p, Module.finrank ℂ (Submodule.span ℂ (Set.range (v p))) ≤ d) (p : M) :
    base p + κ * (d + 1) / d * energy v p ^ 2 ≤ laplacian B (energy v) p := by
  rw [hLu p]
  simp only [sum_neg_distrib, energy]
  linarith only [hg p, (T p).royden (v p) hk (hf p) hd (hr p)]

/-- Pointwise estimates of Theorem 3.21 for an arbitrary positive upper
bound on the rank. In particular d may be the maximum rank. -/
theorem relativeYauRoyden (T : M → KahlerTensor V)
    (hM : CompactSpace M ∨ OmoriYau B)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (energy v))
    (hLu : ChernLu B v grad base (fun p x y => -(T p).K x y))
    (hg : ∀ p, 0 ≤ grad p) (hm : 0 ≤ μ) (hb : ∀ p, -μ * energy v p ≤ base p)
    (hk : 0 < κ) (hf : ∀ p x, κ * ‖x‖ ^ 4 ≤ (T p).K x x)
    {d : ℕ} (hd : 0 < d)
    (hr : ∀ p, Module.finrank ℂ (Submodule.span ℂ (Set.range (v p))) ≤ d) :
    TraceAndForm v (μ * d / (κ * (d + 1))) := by
  have hΔ (p : M) :=
    (add_le_add_left (hb p) _).trans (roydenDifferential B v T hLu hg hk.le hf hd hr p)
  apply traceAndForm_of_energy
  intro p
  have h := quadraticOmoriYau B (by positivity) hM he (energy_nonneg v) hΔ p
  rw [max_eq_left hm, inv_div, mul_comm, ← mul_div_assoc] at h
  exact h

/-- Flatness in Corollary 3.22, in the vertical differential frame.
When only the base term is strictly positive, compactness bounds the energy
and upgrades the linear term to a quadratic lower bound. -/
theorem flatOfCurvature (T : M → KahlerTensor V) (hM : CompactSpace M)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (energy v))
    (hLu : ChernLu B v grad base (fun p x y => -(T p).K x y))
    (hg : ∀ p, 0 ≤ grad p) (hm : 0 ≤ μ) (hb : ∀ p, μ * energy v p ≤ base p)
    (hk : 0 ≤ κ) (hf : ∀ p x, κ * ‖x‖ ^ 4 ≤ (T p).K x x)
    (hpos : 0 < μ + κ) : ∀ p i, v p i = 0 := by
  intro p
  let d := maxRank v + 1
  have hd : 0 < d := Nat.succ_pos _
  have hrd := roydenDifferential B v T hLu hg hk hf hd
    (fun q => (rank_le v q).trans (Nat.le_succ _))
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn ⟨p, Set.mem_univ p⟩ he.continuous.continuousOn
  have hq' : 0 < energy v q + 1 := by linarith [energy_nonneg v q]
  have hc : 0 < μ / (energy v q + 1) + κ * (d + 1) / d := by
    rcases hm.eq_or_lt with h | h
    · have hk' : 0 < κ := by linarith
      positivity
    · positivity
  have hΔ (x : M) :
      -(0 : ℝ) * energy v x + (μ / (energy v q + 1) + κ * (d + 1) / d) * energy v x ^ 2 ≤
      laplacian B (energy v) x := by
    have hx : μ / (energy v q + 1) * energy v x ^ 2 ≤ μ * energy v x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq']
      have hxq : energy v x ≤ energy v q + 1 := by linarith [show energy v x ≤ energy v q from hq (Set.mem_univ x)]
      linarith only [mul_le_mul_of_nonneg_left hxq (mul_nonneg hm (energy_nonneg v x))]
    linarith only [hx, hb x, hrd x]
  have hz := quadraticOmoriYau B hc (.inl hM) he (energy_nonneg v) hΔ p
  exact (energy_zero v p).mp (le_antisymm (by simpa using hz) (energy_nonneg v p))

end NonlinearBKNMorphism.Schwarz
