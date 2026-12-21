import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangential and normal energies

The four entries live in the Hilbert spaces of coefficients in a unitary
frame. The same calculations apply to an individual direction and to an
orthogonal sum over the frame. We use the signs of §2.2 and §5.4 of sec.tex.
-/
noncomputable section

namespace NonlinearBKNMorphism

/-- In order, ∂u, ∂̄u, θu and θ̄u. The last two entries are evaluations
of the fields, before the minus sign in covariant differentiation. -/
structure Components (E : Type*) where
  p : E
  q : E
  t : E
  b : E

namespace Components

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (c : Components E)

def prime : ℝ := ‖c.p‖ ^ 2 + ‖c.b‖ ^ 2
def doublePrime : ℝ := ‖c.q‖ ^ 2 + ‖c.t‖ ^ 2
def energy : ℝ := ‖c.p - c.t‖ ^ 2 + ‖c.q - c.b‖ ^ 2
def conjugateEnergy : ℝ := ‖c.p + c.t‖ ^ 2 + ‖c.q + c.b‖ ^ 2

def IsFlat : Prop := c.p = c.t ∧ c.q = c.b
def IsHiggs : Prop := c.q = 0 ∧ c.t = 0

/-- Real part of the pairings in the anomaly of Theorem 5.34, including
the factor 4. Mathlib conjugates the first argument. -/
def pairing : ℝ := 4 * ((inner ℂ c.p c.t).re + (inner ℂ c.q c.b).re)

omit [InnerProductSpace ℂ E] in
private theorem norm_pair_zero (a b : E) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖)]
  simp

omit [InnerProductSpace ℂ E] in
theorem prime_nonneg : 0 ≤ c.prime := add_nonneg (sq_nonneg _) (sq_nonneg _)
omit [InnerProductSpace ℂ E] in
theorem conjugate_nonneg : 0 ≤ c.conjugateEnergy := add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [InnerProductSpace ℂ E] in
theorem energy_zero_iff : c.energy = 0 ↔ c.IsFlat := by
  simp [energy, IsFlat, norm_pair_zero, sub_eq_zero]

omit [InnerProductSpace ℂ E] in
theorem doublePrime_zero_iff : c.doublePrime = 0 ↔ c.IsHiggs := by
  simp [doublePrime, IsHiggs, norm_pair_zero]

omit [InnerProductSpace ℂ E] in
theorem IsFlat.eq_energies {c : Components E} (h : c.IsFlat) : c.prime = c.doublePrime := by
  simp [prime, doublePrime, h.1, h.2, add_comm]

omit [InnerProductSpace ℂ E] in
theorem IsHiggs.flat_iff {c : Components E} (h : c.IsHiggs) : c.IsFlat ↔ c.prime = 0 := by
  simp [IsFlat, prime, h.1, h.2, norm_pair_zero,
    eq_comm (a := (0 : E))]

theorem IsFlat.conjugate_eq {c : Components E} (h : c.IsFlat) :
    c.conjugateEnergy = 4 * c.doublePrime := by
  simp only [conjugateEnergy, doublePrime, h.1, h.2, ← two_smul ℝ, norm_smul,
    Real.norm_ofNat]
  ring

omit [InnerProductSpace ℂ E] in
theorem IsHiggs.conjugate_eq {c : Components E} (h : c.IsHiggs) :
    c.conjugateEnergy = c.energy := by simp [conjugateEnergy, energy, h.1, h.2]

theorem polarization : c.conjugateEnergy - c.energy = c.pairing := by
  simp only [conjugateEnergy, energy, pairing, @norm_add_sq ℂ, @norm_sub_sq ℂ,
    RCLike.re_to_complex]
  ring

omit [InnerProductSpace ℂ E] in
/-- Corollary 4.16, expressed through the two differences of norms
given by the pointwise BKN identity for the shifted connections. -/
theorem shifted :
    c.conjugateEnergy - c.energy =
      (‖c.p + c.t‖ ^ 2 - ‖c.q - c.b‖ ^ 2) -
      (‖c.p - c.t‖ ^ 2 - ‖c.q + c.b‖ ^ 2) := by
  unfold energy conjugateEnergy
  ring

variable (F : Submodule ℂ E) [F.HasOrthogonalProjection]

def proj : Components E :=
  ⟨F.starProjection c.p, F.starProjection c.q, F.starProjection c.t, F.starProjection c.b⟩

/-- The quotient E/F is realized as the orthogonal complement. -/
abbrev normal : Components E := c.proj Fᗮ

private theorem normal_zero (x : E) : Fᗮ.starProjection x = 0 ↔ x ∈ F := by
  simp [sub_eq_zero, eq_comm (b := F.starProjection _), Submodule.starProjection_eq_self_iff]

theorem normal_flat_iff : (c.normal F).IsFlat ↔ c.p - c.t ∈ F ∧ c.q - c.b ∈ F := by
  simp only [IsFlat, normal, proj]
  rw [← sub_eq_zero (a := Fᗮ.starProjection c.p), ← sub_eq_zero (a := Fᗮ.starProjection c.q),
    ← map_sub, ← map_sub]
  rw [normal_zero, normal_zero]

theorem normal_higgs_iff : (c.normal F).IsHiggs ↔ c.q ∈ F ∧ c.t ∈ F := by
  simp [IsHiggs, normal, proj, sub_eq_zero, eq_comm (b := F.starProjection _),
    Submodule.starProjection_eq_self_iff]

/-- The signed tangential correction in Definition 5.22. -/
def correction : ℝ :=
  -‖F.starProjection c.p‖ ^ 2 + ‖F.starProjection c.q‖ ^ 2 +
    (‖F.starProjection c.t‖ ^ 2 - ‖F.starProjection c.b‖ ^ 2)

/-- The subtraction step of Theorem 5.27. No vanishing of the tangential
Higgs term is imposed. -/
theorem normal_difference :
    (c.normal F).prime - (c.normal F).doublePrime =
      c.prime - c.doublePrime + c.correction F := by
  simp only [normal, prime, doublePrime, proj, correction]
  linarith only [F.norm_sq_eq_add_norm_sq_starProjection c.p,
    F.norm_sq_eq_add_norm_sq_starProjection c.q, F.norm_sq_eq_add_norm_sq_starProjection c.b,
    F.norm_sq_eq_add_norm_sq_starProjection c.t]

/-- Theorem 5.34, including the sign of Φ. -/
theorem normal_anomaly :
    (c.normal F).conjugateEnergy - (c.normal F).energy =
      c.conjugateEnergy - c.energy - (c.proj F).pairing := by
  rw [← polarization]
  simp only [normal, conjugateEnergy, energy, proj, ← map_add, ← map_sub]
  linarith only [F.norm_sq_eq_add_norm_sq_starProjection (c.p + c.t),
    F.norm_sq_eq_add_norm_sq_starProjection (c.q + c.b),
    F.norm_sq_eq_add_norm_sq_starProjection (c.p - c.t),
    F.norm_sq_eq_add_norm_sq_starProjection (c.q - c.b)]

end Components
end NonlinearBKNMorphism
