import ComplexFiberBundle.Geometry.Mabuchi.BesselLocalDifferences
import ComplexFiberBundle.Geometry.Mabuchi.SmoothOfBoundedDiff

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
open ComplexFiberBundle.Analysis.Elliptic.Bessel
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E ι σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The zeroth-order term and one first derivative in each real direction. -/
def firstWord : Option ι → List ι
  | none => []
  | some i => [i]

private def shiftedWord (p : Option ι × Option ι) : List ι :=
  match p.2 with
  | none => firstWord p.1
  | some i => i :: i :: firstWord p.1

private def shiftedIndex (a : Option ι → σ) (N : σ → σ) (p : Option ι × Option ι) : σ :=
  match p.2 with
  | none => a p.1
  | some _ => N (a p.1)

omit [Fintype ι] in
private theorem shiftedLength (p : Option ι × Option ι) : (shiftedWord p).length ≤ 3 := by
  rcases p with ⟨_|i,_|j⟩ <;> simp [shiftedWord,firstWord]

omit [FiniteDimensional ℝ E] in
private theorem shiftedPair (w : σ → E → ℝ) (N : σ → σ)
    (hn : ∀ i, w (N i) = -w i) (hm : ∀ i, MemLp (w i) 2 μ)
    (a : Option ι → σ) (f : E → ℝ) (hf : Test f) (i : Option ι) :
    (∫ x, w (a i) x * jet b (firstWord i) (shift b f) x ∂μ) =
      ∑ j, ∫ x, w (shiftedIndex a N (i,j)) x * jet b (shiftedWord (i,j)) f x ∂μ := by
  have hj : jet b (firstWord i) (shift b f) = shift b (jet b (firstWord i) f) := by
    cases i with
    | none => rfl
    | some i => exact jet_shift b hf i
  rw [hj,Fintype.sum_option]
  let g := jet b (firstWord i) f
  have hg : Test g := hf.jet b _
  change (∫ x, w (a i) x * (g x - ∑ j, jet b [j,j] g x) ∂μ) =
    (∫ x, w (a i) x * g x ∂μ) + ∑ j, ∫ x, w (N (a i)) x * jet b [j,j] g x ∂μ
  have hI (j) (_ : j ∈ Finset.univ) :
      Integrable (fun x => w (a i) x * jet b [j,j] g x) μ :=
    (hm _).integrable_mul ((hg.jet b _).memLp μ)
  simp only [hn,Pi.neg_apply,neg_mul,integral_neg,Finset.sum_neg_distrib,
    mul_sub,Finset.mul_sum]
  have h0 : Integrable (fun x => w (a i) x * g x) μ := (hm (a i)).integrable_mul (hg.memLp μ)
  rw [integral_sub h0 (integrable_finsetSum _ hI),
    integral_finsetSum _ hI,sub_eq_add_neg]

/-- A finite or infinite family of localized real components closed under
the weak first-order right hand side of the shifted Laplacian has smooth
representatives. No derivatives of the unknowns are assumed. -/
theorem smooth_of_shift_family (w : σ → E → ℝ) (N : σ → σ)
    (hn : ∀ i, w (N i) = -w i) (hm : ∀ i, MemLp (w i) 2 μ)
    (hc : ∀ i, HasCompactSupport (w i))
    (he : ∀ i, ∃ a : Option ι → σ, ∀ f, Test f →
      (∫ x, w i x * shift b f x ∂μ) =
        ∑ j, ∫ x, w (a j) x * jet b (firstWord j) f x ∂μ)
    (i : σ) : ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ w i =ᵐ[μ] g := by
  apply smooth_of_boundedDiff b μ _ (hc i) (hm i)
  intro k
  induction k generalizing i with
  | zero =>
    refine ⟨lpNorm (w i) 2 μ,fun l hl _ => ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    exact le_rfl
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih i
    obtain ⟨a,ha⟩ := he i
    let q := fun p => w (shiftedIndex a N p)
    let d : Empty → E → ℝ := Empty.elim
    let v : Empty → List ι := Empty.elim
    have eq (f) (hf : Test f) : (∫ x, w i x * op b f x ∂μ) =
        (∑ e : Empty, ∫ x, (w i * d e) x * jet b (v e) f x ∂μ) +
        ∑ p, ∫ x, q p x * jet b (shiftedWord p) f x ∂μ := by
      rw [Finset.sum_of_isEmpty,zero_add,op,ha _ (hf.shift b),Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ => shiftedPair b μ w N hn hm a f hf j
    refine bounded_diff_succ b μ (d := d) (q := q) (δ := 0) le_rfl (by simp)
      hC (fun p => ih _) (fun e => e.elim) ?_
    exact diff_weak_bound b μ (hm i) (fun e => e.elim) (fun p => hm _)
      (fun e => e.elim) shiftedLength eq

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
