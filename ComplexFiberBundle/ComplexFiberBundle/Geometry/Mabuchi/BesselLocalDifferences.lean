import ComplexFiberBundle.Geometry.Mabuchi.BesselDifferenceIteration
import ComplexFiberBundle.Geometry.Mabuchi.BesselMultiplier
import ComplexFiberBundle.Geometry.Mabuchi.BesselDifferenceBound
import ComplexFiberBundle.Geometry.Mabuchi.BesselEstimate
import ComplexFiberBundle.Geometry.Mabuchi.BesselDensity

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E ι I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Fintype I]
    (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]

section WeakBound
variable {J : Type} [Fintype J]

/-- Among the lower-order terms move the outermost difference back to the test.
The derivative estimate for a single difference then involves jets of order at
most four in both sums. -/
theorem diff_weak_bound {g : E → ℝ} {p : I → E → ℝ} {q : J → E → ℝ}
    {w : I → List ι} {v : J → List ι}
    (hg : MemLp g 2 μ) (hp : ∀ i, MemLp (p i) 2 μ) (hq : ∀ j, MemLp (q j) 2 μ)
    (hw : ∀ i, (w i).length ≤ 4) (hv : ∀ j, (v j).length ≤ 3)
    (heq : ∀ f, Test f → (∫ x, g x * op b f x ∂μ) =
      (∑ i, ∫ x, p i x * jet b (w i) f x ∂μ) +
        ∑ j, ∫ x, q j x * jet b (v j) f x ∂μ)
    (r : ι × ℝ) (l : List (ι × ℝ)) :
    lpNorm (diff b (r :: l) g) 2 μ ≤
      (∑ i, lpNorm (diff b (r :: l) (p i)) 2 μ) +
        ∑ j, lpNorm (diff b l (q j)) 2 μ := by
  refine norm_test_bound b μ _ (hg.diff b (r :: l)) _ (add_nonneg
    (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
    (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)) ?_
  intro f hf
  rw [diff_weak b μ hg hp hq heq (r :: l) hf,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (abs_sum_le_common _ _ _ ?_)
    (abs_sum_le_common _ _ _ ?_))
  · intro i
    refine (abs_pair_le ((hp i).diff b (r :: l)) ((hf.jet b (w i)).memLp μ)).trans ?_
    exact mul_le_mul_of_nonneg_left (jet_le_op b μ hf (w i) (hw i)) lpNorm_nonneg
  · intro j
    have ht := hf.jet b (v j)
    rw [diff, integral_D_mul (b r.1) r.2 ((hq j).diff b l) (ht.memLp μ), abs_neg]
    refine (abs_pair_le ((hq j).diff b l) ((ht.D (b r.1) (-r.2)).memLp μ)).trans ?_
    apply mul_le_mul_of_nonneg_left _ lpNorm_nonneg
    exact (lpNorm_D_le b r.1 (-r.2) μ ht).trans
      (jet_le_op b μ hf (r.1 :: v j) (Nat.succ_le_succ (hv j)))

end WeakBound

/-- Uniform L² bounds at every order for a localized weak solution. The
induction is simultaneous over all test cutoffs supported in the domain. -/
theorem local_bounded_diff (U : Set E) (u : E → ℝ)
    (h : ∀ χ, TestOn U χ → MemLp (u * χ) 2 μ)
    (d : I → E → ℝ) (w : I → List ι) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : (Fintype.card I : ℝ) * δ < 1)
    (hd : ∀ i, Test (d i)) (hbound : ∀ i x, |d i x| ≤ δ)
    (hw : ∀ i, (w i).length ≤ 4) (heq : LocalEquation b μ U u d w) :
    ∀ χ, TestOn U χ → ∀ k : ℕ, ∃ C : ℝ, BoundedDiff b μ (u * χ) k C := by
  intro χ hχ k
  induction k generalizing χ with
  | zero =>
    refine ⟨lpNorm (u * χ) 2 μ, ?_⟩
    intro l hl _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    exact le_rfl
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih χ hχ
    obtain ⟨m,a,v,ha,hv,he⟩ := heq χ hχ
    have hp (i : I) : MemLp ((u * χ) * d i) 2 μ := by
      rw [mul_assoc]
      exact h _ (hχ.mul_right (hd i).1)
    have hq (j : Fin m) : MemLp (u * a j) 2 μ := h _ (ha j)
    refine bounded_diff_succ b μ (d := d) (q := fun j => u * a j)
      hδ hsmall hC (fun j => ih _ (ha j)) ?_ ?_
    · exact fun i => diff_mul_bound b μ (h _ hχ) hC (hd i) (hbound i)
    · exact diff_weak_bound b μ (h _ hχ) hp hq hw hv he

end ComplexFiberBundle.Analysis.Elliptic.Bessel
