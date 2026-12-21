import NonlinearBKNMorphism.Algebra.Hermitian.Normal
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integration and vanishing of the normal operators

We allow a different Hermitian space at each point. Only the scalar
energies have to be continuous. This avoids a global trivialization.
-/
noncomputable section
namespace NonlinearBKNMorphism

open MeasureTheory

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [CompactSpace S] {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {n : ℕ} {E : S → Type*} [∀ s, NormedAddCommGroup (E s)]

/-- Full support is needed here. An almost-everywhere conclusion for an
arbitrary measure would not suffice. -/
theorem integral_vanish {u : S → ℝ} (hc : Continuous u) (hn : ∀ s, 0 ≤ u s)
    (hz : ∫ s, u s ∂μ = 0) (s : S) : u s = 0 := by
  by_contra ne
  have := hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ)
    (HasCompactSupport.of_compactSpace _) hn ne
  exact this.ne' hz

namespace Frame

variable (C : (s : S) → Fin n → Components (E s))

def prime (s : S) : ℝ := ∑ i, (C s i).prime
def doublePrime (s : S) : ℝ := ∑ i, (C s i).doublePrime
def energy (s : S) : ℝ := ∑ i, (C s i).energy
def conjugate (s : S) : ℝ := ∑ i, (C s i).conjugateEnergy
def Flat : Prop := ∀ s i, (C s i).IsFlat
def Higgs : Prop := ∀ s i, (C s i).IsHiggs

omit [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S] in
theorem double_zero_iff : (∀ s, doublePrime C s = 0) ↔ Higgs C := by
  simp only [doublePrime, Higgs]
  apply forall_congr'
  intro s
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    show 0 ≤ (C s i).doublePrime from add_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp [Components.doublePrime_zero_iff]

omit [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S] in
theorem flat_iff_of_higgs (h : Higgs C) : Flat C ↔ ∀ s, prime C s = 0 := by
  apply forall_congr'
  intro s
  unfold prime
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (C s i).prime_nonneg)]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun i => (h s i).flat_iff

variable (μ) in
omit [μ.IsOpenPosMeasure] in
/-- Integration of a trace identity. The normalization uses ω^n, as in
the paper, so the trace is divided by n in the definition of degree. -/
theorem integrate_degree (hn : 0 < n) (a : S → ℝ)
    (hp : Continuous (prime C)) (hq : Continuous (doublePrime C))
    (h : ∀ s, prime C s - doublePrime C s = a s) :
    (∫ s, prime C s ∂μ) - (∫ s, doublePrime C s ∂μ) =
      (n : ℝ) * ∫ s, a s / n ∂μ := by
  have ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← integral_sub (hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => by
    simp only [h, mul_div_cancel₀ _ ne])

variable {C} in
/-- Vanishing and the sign of the combined degree, with both directions
of the criterion for a Higgs sub-fibration. -/
theorem degree_criterion (hn : 0 < n) {a : ℝ}
    (hp : Continuous (prime C))
    (h : (∫ s, prime C s ∂μ) - (∫ s, doublePrime C s ∂μ) = (n : ℝ) * a) :
    (Flat C → a = 0) ∧ (Higgs C → 0 ≤ a ∧ (Flat C ↔ a = 0)) := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : Flat C → a = 0 := by
    intro f
    have e : prime C = doublePrime C := funext fun s =>
      Finset.sum_congr rfl fun i _ => (f s i).eq_energies
    rw [e, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left pos.ne'
  refine ⟨hf, fun g => ?_⟩
  have e : doublePrime C = 0 := funext ((double_zero_iff C).mpr g)
  rw [e] at h
  simp only [Pi.zero_apply, integral_zero, sub_zero] at h
  have nn : ∀ s, 0 ≤ prime C s := fun s => Finset.sum_nonneg fun i _ => (C s i).prime_nonneg
  refine ⟨nonneg_of_mul_nonneg_right (h ▸ integral_nonneg nn) pos, hf, fun ha => ?_⟩
  rw [ha, mul_zero] at h
  exact (flat_iff_of_higgs C g).mpr (integral_vanish hp nn h)

variable [∀ s, InnerProductSpace ℂ (E s)]

omit [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S] in
theorem flat_conjugate (f : Flat C) (s : S) :
    conjugate C s - energy C s = 4 * doublePrime C s := by
  unfold conjugate energy doublePrime
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(C s i).energy_zero_iff.mpr (f s i), sub_zero, (f s i).conjugate_eq]

omit [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S] in
omit [∀ s, InnerProductSpace ℂ (E s)] in
theorem higgs_conjugate (g : Higgs C) (s : S) : conjugate C s = energy C s :=
  Finset.sum_congr rfl fun i _ => (g s i).conjugate_eq

/-- Theorem 5.34, final equivalence. The zero integral of the divergence
is the Stokes input. The obstruction integral can have either sign a priori. -/
theorem obstruction (φ δ : S → ℝ) (hc : Continuous (conjugate C))
    (hφ : Integrable φ μ) (hδ : Integrable δ μ) (stokes : ∫ s, δ s ∂μ = 0)
    (h : ∀ s, conjugate C s - energy C s = -2 * δ s - φ s) :
    (Higgs C → (∫ s, φ s ∂μ) = 0) ∧
    (Flat C → (Higgs C ↔ (∫ s, φ s ∂μ) = 0)) := by
  have integ : (∫ s, conjugate C s - energy C s ∂μ) = -(∫ s, φ s ∂μ) := by
    simp only [h, integral_sub (hδ.const_mul (-2)) hφ, integral_const_mul, stokes, mul_zero,
      zero_sub]
  have hz : Higgs C → (∫ s, φ s ∂μ) = 0 := by
    intro g
    simpa only [higgs_conjugate C g, sub_self, integral_zero, eq_neg_iff_add_eq_zero,
      zero_add, neg_eq_zero, eq_comm] using integ
  refine ⟨hz, fun f => ⟨hz, fun z => ?_⟩⟩
  have e : energy C = 0 := by
    funext s
    exact Finset.sum_eq_zero fun i _ => (C s i).energy_zero_iff.mpr (f s i)
  rw [z, neg_zero, e] at integ
  simp only [Pi.zero_apply, sub_zero] at integ
  have van := integral_vanish hc
    (fun s => Finset.sum_nonneg fun i _ => (C s i).conjugate_nonneg) integ
  apply (double_zero_iff C).mp
  intro s
  have hx := flat_conjugate C f s
  rw [van, e, Pi.zero_apply, sub_zero] at hx
  linarith

end Frame
end NonlinearBKNMorphism
