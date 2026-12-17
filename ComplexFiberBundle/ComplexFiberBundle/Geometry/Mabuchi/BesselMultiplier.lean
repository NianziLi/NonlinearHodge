import ComplexFiberBundle.Geometry.Mabuchi.BesselDifference

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal

namespace ComplexFiberBundle.Analysis.Elliptic.Bessel

set_option maxHeartbeats 2400000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : Module.Basis ι ℝ E)

theorem diff_add (l : List (ι × ℝ)) (f g : E → ℝ) :
    diff b l (f + g) = diff b l f + diff b l g := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    funext x
    simp only [diff,ih,D,Pi.add_apply]
    ring

theorem diff_translate (l : List (ι × ℝ)) (f : E → ℝ) (y : E) :
    diff b l (f ∘ (· + y)) = (diff b l f) ∘ (· + y) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    funext x
    simp only [diff,ih,D,Function.comp_apply]
    rw [add_right_comm x y]

/-- The commutator of the ordered difference operator and multiplication by a. -/
def diffCommutator (l : List (ι × ℝ)) (f a : E → ℝ) : E → ℝ :=
  diff b l (f * a) - diff b l f * a

private theorem product_step (p : ι × ℝ) (f a : E → ℝ) :
    diff b [p] (f * a) =
      diff b [p] f * a + (f ∘ (· + p.2 • b p.1)) * diff b [p] a := by
  funext x
  simp only [diff,D,Pi.mul_apply,Pi.add_apply,Function.comp_apply]
  ring

theorem diffCommutator_append (l : List (ι × ℝ)) (p : ι × ℝ) (f a : E → ℝ) :
    diffCommutator b (l ++ [p]) f a =
      diffCommutator b l (diff b [p] f) a +
      diffCommutator b l (f ∘ (· + p.2 • b p.1)) (diff b [p] a) +
      diff b l (f ∘ (· + p.2 • b p.1)) * diff b [p] a := by
  unfold diffCommutator
  rw [diff_append,diff_append,product_step,diff_add]
  abel

section Measure
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [NormedSpace ℝ E] in
theorem memLp_mul_bound {f a : E → ℝ} {δ : ℝ} (hf : MemLp f 2 μ)
    (ha : Continuous a) (hδ : ∀ x, |a x| ≤ δ) :
    MemLp (f * a) 2 μ ∧ lpNorm (f * a) 2 μ ≤ δ * lpNorm f 2 μ := by
  have hδ₀ := (abs_nonneg _).trans (hδ 0)
  have hg : MemLp (δ • (fun x => ‖f x‖)) 2 μ := hf.norm.const_mul δ
  have h : ∀ x, ‖(f * a) x‖ ≤ (δ • (fun y => ‖f y‖)) x := by
    intro x
    simp only [Pi.mul_apply,norm_mul,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hδ x) (norm_nonneg _)
  refine ⟨hg.mono' (hf.aestronglyMeasurable.mul ha.aestronglyMeasurable)
    (.of_forall h), (lpNorm_mono_real hg h).trans ?_⟩
  rw [lpNorm_const_smul,lpNorm_norm hf.aestronglyMeasurable]
  simp [Real.norm_eq_abs,abs_of_nonneg hδ₀]

end Measure

variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem lpNorm_translate (l : List (ι × ℝ)) {f : E → ℝ} (hf : MemLp f 2 μ) (y : E) :
    lpNorm (diff b l (f ∘ (· + y))) 2 μ = lpNorm (diff b l f) 2 μ := by
  rw [diff_translate,← toReal_eLpNorm,← toReal_eLpNorm,
    eLpNorm_comp_measurePreserving (hf.diff b l).aestronglyMeasurable
      (measurePreserving_add_right μ y)]

/-- The bound is uniform in the two functions once the lower difference norms
of f and the multiplier bounds have been fixed. -/
private theorem uniform_commutator {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (n : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f a : E → ℝ), MemLp f 2 μ → Test a →
      (∀ l : List (ι × ℝ), l.length < n → (∀ p ∈ l, |p.2| ≤ 1) →
        lpNorm (diff b l f) 2 μ ≤ C) →
      (∀ l : List (ι × ℝ), l.length ≤ n → ∀ x, |diff b l a x| ≤ A) →
      ∀ l : List (ι × ℝ), l.length ≤ n → (∀ p ∈ l, |p.2| ≤ 1) →
        lpNorm (diffCommutator b l f a) 2 μ ≤ R := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro f a hf ha hdf hda l hl _
    have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [h,diffCommutator,diff]
  | succ n ih =>
    obtain ⟨R,hR,h⟩ := ih
    have hR' : 0 ≤ R + R + A * C := by positivity
    refine ⟨_,hR',?_⟩
    intro f a hf ha hdf hda l hl hs
    cases l using List.reverseRecOn with
    | nil => simpa [diffCommutator,diff] using hR'
    | append_singleton l p =>
      have hl' : l.length ≤ n := by simpa using hl
      have hs' : ∀ q ∈ l, |q.2| ≤ 1 :=
        fun q hq => hs q (List.mem_append.mpr (.inl hq))
      have hp : |p.2| ≤ 1 := hs p (by simp)
      let y := p.2 • b p.1
      have h₁ : lpNorm (diffCommutator b l (diff b [p] f) a) 2 μ ≤ R := by
        refine h _ _ (hf.diff b [p]) ha ?_ (fun t ht => hda t (by omega)) l hl' hs'
        intro t ht ht'
        rw [← diff_append]
        apply hdf _ (by simp [ht])
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact ht' q hq
        · rw [List.mem_singleton] at hq
          rw [hq]
          exact hp
      have h₂ : lpNorm (diffCommutator b l (f ∘ (· + y)) (diff b [p] a)) 2 μ ≤ R := by
        refine h _ _ (hf.comp_measurePreserving (measurePreserving_add_right μ y))
          (ha.diff b [p]) ?_ ?_ l hl' hs'
        · intro t ht ht'
          rw [lpNorm_translate b μ t hf]
          exact hdf t (by omega) ht'
        · intro t ht
          rw [← diff_append]
          exact hda _ (by simpa using ht)
      obtain ⟨hm,hn⟩ := memLp_mul_bound
        ((hf.comp_measurePreserving (measurePreserving_add_right μ y)).diff b l)
        (ha.diff b [p]).1.continuous (hda [p] (by simp))
      rw [lpNorm_translate b μ l hf] at hn
      have h₃ := hn.trans (mul_le_mul_of_nonneg_left (hdf l (by omega) hs') hA)
      have hmem : MemLp (diffCommutator b l (diff b [p] f) a) 2 μ := by
        have ha' : ∀ x, |a x| ≤ A := hda [] (by simp)
        have hg := hf.diff b [p]
        exact ((memLp_mul_bound hg ha.1.continuous ha').1.diff b l).sub
          (memLp_mul_bound (hg.diff b l) ha.1.continuous ha').1
      rw [diffCommutator_append]
      refine (lpNorm_add_le' hm (by norm_num)).trans ?_
      exact add_le_add ((lpNorm_add_le hmem (by norm_num)).trans
        (add_le_add h₁ h₂)) h₃

variable [Fintype ι] {f a : E → ℝ} {k : ℕ} {C δ : ℝ}

theorem diffCommutator_bound (hf : MemLp f 2 μ) (hd : BoundedDiff b μ f k C) (ha : Test a) :
    ∃ R : ℝ, ∀ l : List (ι × ℝ), l.length ≤ k + 1 → (∀ p ∈ l, |p.2| ≤ 1) →
        lpNorm (diffCommutator b l f a) 2 μ ≤ R := by
  obtain ⟨A,hA⟩ := ha.bounded_diff b (k + 1)
  have hA₀ := (abs_nonneg _).trans (hA [] (by simp) 0)
  have hC₀ := lpNorm_nonneg.trans (hd [] (by simp) (by simp))
  obtain ⟨R,_,h⟩ := uniform_commutator b μ hA₀ hC₀ (k + 1)
  exact ⟨R,h f a hf ha (fun l hl => hd l (by omega)) hA⟩

theorem diff_mul_bound (hf : MemLp f 2 μ) (hd : BoundedDiff b μ f k C)
    (ha : Test a) (ha' : ∀ x, |a x| ≤ δ) :
    ∃ R : ℝ, ∀ l : List (ι × ℝ), l.length ≤ k + 1 → (∀ p ∈ l, |p.2| ≤ 1) →
      lpNorm (diff b l (f * a)) 2 μ ≤ δ * lpNorm (diff b l f) 2 μ + R := by
  obtain ⟨R,hR⟩ := diffCommutator_bound b μ hf hd ha
  refine ⟨R,?_⟩
  intro l hl hs
  obtain ⟨hm,hn⟩ := memLp_mul_bound (hf.diff b l) ha.1.continuous ha'
  have h : diff b l (f * a) = diff b l f * a + diffCommutator b l f a := by
    unfold diffCommutator
    abel
  rw [h]
  exact (lpNorm_add_le hm (by norm_num)).trans (add_le_add hn (hR l hl hs))

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
