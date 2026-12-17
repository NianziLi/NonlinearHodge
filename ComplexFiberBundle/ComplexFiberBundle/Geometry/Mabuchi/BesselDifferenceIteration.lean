import ComplexFiberBundle.Geometry.Mabuchi.BesselLocalPairing
import ComplexFiberBundle.Geometry.Mabuchi.BesselDifference
import ComplexFiberBundle.Geometry.Mabuchi.BesselLocalData

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Iteration
variable {E ι I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [Fintype I] [Fintype J]
    (b : Module.Basis ι ℝ E) (μ : Measure E)

/-- A discrete estimate for one more derivative. The lower-order family
requires bounds only for lists shorter by one. The principal coefficients
may instead lose a uniformly bounded remainder. -/
theorem bounded_diff_succ {g : E → ℝ} {d : I → E → ℝ} {q : J → E → ℝ}
    {k : ℕ} {C δ : ℝ} (hδ : 0 ≤ δ) (hsmall : (Fintype.card I : ℝ) * δ < 1)
    (hg : BoundedDiff b μ g k C) (hq : ∀ j, ∃ B, BoundedDiff b μ (q j) k B)
    (hmul : ∀ i, ∃ R : ℝ, ∀ l : List (ι × ℝ), l.length ≤ k + 1 →
      (∀ p ∈ l, |p.2| ≤ 1) →
        lpNorm (diff b l (g * d i)) 2 μ ≤ δ * lpNorm (diff b l g) 2 μ + R)
    (hstep : ∀ r l, lpNorm (diff b (r :: l) g) 2 μ ≤
      (∑ i, lpNorm (diff b (r :: l) (g * d i)) 2 μ) +
        ∑ j, lpNorm (diff b l (q j)) 2 μ) :
    ∃ B, BoundedDiff b μ g (k + 1) B := by
  choose R hR using hmul
  choose B hB using hq
  refine ⟨((∑ i, |R i|) + ((∑ j, |B j|) + |C|)) /
      (1 - (Fintype.card I : ℝ) * δ), ?_⟩
  intro l hl hs
  apply absorb_principal R _ δ _ hsmall
  cases l with
  | nil =>
    refine (hg [] (Nat.zero_le _) hs).trans ((le_abs_self _).trans ?_)
    exact le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun _ _ => add_nonneg (mul_nonneg hδ lpNorm_nonneg) (abs_nonneg _))
      (le_add_of_nonneg_left (by positivity))
  | cons r l =>
    refine (hstep r l).trans (add_le_add ?_ ?_)
    · exact Finset.sum_le_sum fun i _ =>
        (hR i _ hl hs).trans (add_le_add_right (le_abs_self _) _)
    · apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      apply Finset.sum_le_sum
      intro j _
      exact (hB j l (Nat.le_of_succ_le_succ hl)
        (fun p hp => hs p (List.mem_cons_of_mem _ hp))).trans (le_abs_self _)

end Iteration

variable {E ι I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Fintype I]
    (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]

variable {J : Type} [Fintype J]

/-- Constant coefficient jets commute with the adjoint difference on tests.
Consequently every list of differences may be passed to all coefficients of
the weak identity simultaneously. -/
theorem diff_weak {g : E → ℝ} {p : I → E → ℝ} {q : J → E → ℝ}
    {w : I → List ι} {v : J → List ι}
    (hg : MemLp g 2 μ) (hp : ∀ i, MemLp (p i) 2 μ) (hq : ∀ j, MemLp (q j) 2 μ)
    (heq : ∀ f, Test f → (∫ x, g x * op b f x ∂μ) =
      (∑ i, ∫ x, p i x * jet b (w i) f x ∂μ) +
        ∑ j, ∫ x, q j x * jet b (v j) f x ∂μ)
    (l : List (ι × ℝ)) {f : E → ℝ} (hf : Test f) :
    (∫ x, diff b l g x * op b f x ∂μ) =
      (∑ i, ∫ x, diff b l (p i) x * jet b (w i) f x ∂μ) +
        ∑ j, ∫ x, diff b l (q j) x * jet b (v j) f x ∂μ := by
  rw [integral_diff_mul b l hg ((hf.op b).memLp μ), diff_op b _ hf,
    heq _ (hf.diff b _), mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_diff_mul b l (hp i) ((hf.jet b (w i)).memLp μ), diff_jet b _ _ hf]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_diff_mul b l (hq j) ((hf.jet b (v j)).memLp μ), diff_jet b _ _ hf]

end ComplexFiberBundle.Analysis.Elliptic.Bessel
