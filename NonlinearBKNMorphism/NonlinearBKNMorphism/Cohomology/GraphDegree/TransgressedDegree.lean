import NonlinearBKNMorphism.Algebra.ExteriorPowers.Exterior
import NonlinearBKNMorphism.Analysis.Bochner.Energy
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Transgressed degree of a graph

Proposition 6.14. We work in frames for integration. On each fiber use
a reference measure and a positively oriented frame of reference volume
one. The measure is held fixed when the two-form changes. Thus the density
of the new volume is obtained by evaluating the exterior power on the
frame. The chosen horizontal lifts insert the base arguments in the
fiber integral. No connectedness or triviality of the fibers is used.

On the base we use the trace formula of §3 against the measure ω_S^n.
The result is uniform in all choices of frames and lifts. Smoothness of
the fiber integral as a function of the base is not needed here. For
the last integration, the two trace densities are assumed integrable.
-/

noncomputable section

namespace NonlinearBKNMorphism.GraphDegree

open MeasureTheory NonlinearBKNMorphism.Bochner

variable {S B E V : Type*} {Y : S → Type*} [∀ s, MeasurableSpace (Y s)]
variable [AddCommGroup B] [Module ℝ B] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup V] [Module ℝ V] {k n : ℕ}

/-- Pointwise data for the coordinate formula for fiber integration.
For k = 0 take counting measure and the empty frame. -/
structure FiberFrames (Y : S → Type*) [∀ s, MeasurableSpace (Y s)]
    (B E : Type*) [AddCommGroup B] [Module ℝ B] [AddCommGroup E] [Module ℝ E] (k : ℕ) where
  ref : (s : S) → Measure (Y s)
  frame : (s : S) → Y s → Fin (2*k) → E
  lift : (s : S) → Y s → B →ₗ[ℝ] E

variable (F : FiberFrames Y B E k)
  (du : (s : S) → Y s → E →ₗ[ℝ] V) (ω : (s : S) → Y s → TwoForm V)

def induced : (s : S) → Y s → TwoForm E :=
  fun s y => (ω s y).compLinearMap (du s y)

def graphInduced : (s : S) → Y s → TwoForm E :=
  fun s y => graphPull (du s y) (ω s y)

namespace FiberFrames

def volume (Ω : (s : S) → Y s → TwoForm E) (s : S) : ℝ :=
  ∫ y, wedgePow (Ω s y) k (F.frame s y) ∂F.ref s

def arguments (s : S) (y : Y s) (a b : B) : Fin (2*(k+1)) → E :=
  (Sum.elim ![F.lift s y a, F.lift s y b] (F.frame s y)) ∘ (join k).symm

def raw (Ω : (s : S) → Y s → TwoForm E) (s : S) (a b : B) : ℝ :=
  (∫ y, wedgePow (Ω s y) (k+1) (F.arguments s y a b) ∂F.ref s) / (k + 1 : ℝ)

/-- Definition 5.30, evaluated on the ordered pair (a,b). -/
def corrected (Ω : (s : S) → Y s → TwoForm E) (ζ : S → TwoForm B)
    (s : S) (a b : B) : ℝ :=
  F.raw Ω s a b - F.volume Ω s * ζ s ![a,b]

theorem graph_volume (s : S) :
    F.volume (graphInduced du ω) s = 2 ^ k * F.volume (induced du ω) s := by
  simp only [volume, graphInduced, induced, graphPull_pow, smul_apply,
    smul_eq_mul, integral_const_mul]

theorem graph_raw (s : S) (a b : B) :
    F.raw (graphInduced du ω) s a b = 2 ^ (k+1) * F.raw (induced du ω) s a b := by
  simp only [raw, graphInduced, induced, graphPull_pow, smul_apply,
    smul_eq_mul, integral_const_mul, mul_div_assoc]

/-- First assertion of Proposition 6.14, as equality on all pairs of
base tangent vectors, including disconnected fibers and k=0. -/
theorem graph_transgressed_form (ζ₁ ζ₂ : S → TwoForm B) :
    F.corrected (graphInduced du ω) (ζ₁ + ζ₂) =
    (2 : ℝ)^k • (F.corrected (induced du ω) ζ₁ + F.corrected (induced du ω) ζ₂) := by
  funext s a b
  simp only [corrected, graph_raw, graph_volume, Pi.add_apply, Pi.smul_apply, add_apply,
    smul_eq_mul, pow_succ]
  ring

variable [Module ℂ B] (e : S → Module.Basis (Fin n) ℂ B)

/-- The top degree base integrand in a unitary frame. -/
def density (Ω : (s : S) → Y s → TwoForm E) (ζ : S → TwoForm B) (s : S) : ℝ :=
  contraction (e s) (F.corrected Ω ζ s) / n

theorem graph_density (ζ₁ ζ₂ : S → TwoForm B) (s : S) :
    F.density e (graphInduced du ω) (ζ₁ + ζ₂) s =
    2 ^ k * (F.density e (induced du ω) ζ₁ s + F.density e (induced du ω) ζ₂ s) := by
  simp only [density, graph_transgressed_form, contraction, Pi.smul_apply,
    smul_eq_mul, Pi.add_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

variable [MeasurableSpace S] (μ : Measure S)

/-- Second assertion of Proposition 6.14, with degree as in §3. -/
theorem graph_transgressed_degree (ζ₁ ζ₂ : S → TwoForm B)
    (h₁ : Integrable (F.density e (induced du ω) ζ₁) μ)
    (h₂ : Integrable (F.density e (induced du ω) ζ₂) μ) :
    degree μ e (F.corrected (graphInduced du ω) (ζ₁ + ζ₂)) =
    2 ^ k * (degree μ e (F.corrected (induced du ω) ζ₁) +
      degree μ e (F.corrected (induced du ω) ζ₂)) := by
  change (∫ s, F.density e (graphInduced du ω) (ζ₁ + ζ₂) s ∂μ) =
    2 ^ k * ((∫ s, F.density e (induced du ω) ζ₁ s ∂μ) +
      ∫ s, F.density e (induced du ω) ζ₂ s ∂μ)
  simp_rw [graph_density]
  rw [integral_const_mul, integral_add h₁ h₂]

/-- Compact base specialization. The two densities need only be continuous. -/
theorem graph_degree_compact [TopologicalSpace S] [CompactSpace S]
    [OpensMeasurableSpace S] [IsLocallyFiniteMeasure μ] (ζ₁ ζ₂ : S → TwoForm B)
    (h₁ : Continuous (F.density e (induced du ω) ζ₁))
    (h₂ : Continuous (F.density e (induced du ω) ζ₂)) :
    degree μ e (F.corrected (graphInduced du ω) (ζ₁ + ζ₂)) =
    2 ^ k * (degree μ e (F.corrected (induced du ω) ζ₁) +
      degree μ e (F.corrected (induced du ω) ζ₂)) :=
  F.graph_transgressed_degree du ω e μ ζ₁ ζ₂
    (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The mean-zero normalization of Remark 6.15 kills the first summand.
The hypothesis is written on pairs, with no assumption about its degree. -/
theorem graph_degree_normalized (ζ₁ ζ₂ : S → TwoForm B)
    (hvol : ∀ s, F.volume (induced du ω) s ≠ 0)
    (hmean : ∀ s a b, ζ₁ s ![a,b] =
      F.raw (induced du ω) s a b / F.volume (induced du ω) s) :
    degree μ e (F.corrected (graphInduced du ω) (ζ₁ + ζ₂)) =
    2 ^ k * degree μ e (F.corrected (induced du ω) ζ₂) := by
  have hz : F.corrected (induced du ω) ζ₁ = 0 := by
    funext s a b
    simp only [corrected, hmean, mul_div_cancel₀ _ (hvol s), sub_self, Pi.zero_apply]
  rw [graph_transgressed_form, hz, zero_add]
  simp only [degree, contraction, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_div_assoc, integral_const_mul]

end FiberFrames
end NonlinearBKNMorphism.GraphDegree
