import ComplexFiberBundle.Geometry.Mabuchi.BesselDifferenceData
import ComplexFiberBundle.Geometry.Mabuchi.BesselTests

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel

set_option maxHeartbeats 2400000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u f : E → ℝ}

theorem Test.D (hf : Test f) (v : E) (h : ℝ) : Test (D v h f) := by
  refine ⟨contDiff_const.mul (((hf.1.comp (contDiff_id.add contDiff_const))).sub hf.1),?_⟩
  apply ((hf.2.comp_homeomorph (Homeomorph.addRight (h • v))).sub hf.2).mono'
  intro x hx
  by_contra hn
  have h₀ := image_eq_zero_of_notMem_tsupport hn
  change f (x + h • v) - f x = 0 at h₀
  exact hx (by rw [Bessel.D,h₀,mul_zero])

theorem Test.diff (hf : Test f) (b : Module.Basis ι ℝ E) (l : List (ι × ℝ)) :
    Test (diff b l f) := by
  induction l with
  | nil => exact hf
  | cons p l ih => exact ih.D _ _

theorem diff_append (b : Module.Basis ι ℝ E) (l r : List (ι × ℝ)) (f : E → ℝ) :
    diff b (l ++ r) f = diff b l (diff b r f) := by
  induction l <;> simp_all [diff]

private theorem fderiv_D (v : E) (h : ℝ) (hf : Test f) (x : E) :
    fderiv ℝ (D v h f) x =
      h⁻¹ • (fderiv ℝ f (x + h • v) - fderiv ℝ f x) := by
  have hd := hf.1.differentiable (by simp)
  have h₁ := (hd (x + h • v)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (h • v))
  exact ((h₁.sub (hd x).hasFDerivAt).const_mul h⁻¹).fderiv

theorem D_jet (b : Module.Basis ι ℝ E) (v : E) (h : ℝ) (l : List ι) (hf : Test f) :
    D v h (jet b l f) = jet b l (D v h f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [jet,jet,← ih]
    dsimp only
    rw [fderiv_D v h (hf.jet b l)]
    rfl

theorem diff_jet (b : Module.Basis ι ℝ E) (l : List (ι × ℝ)) (k : List ι) (hf : Test f) :
    diff b l (jet b k f) = jet b k (diff b l f) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [diff,ih,D_jet b _ _ _ (hf.diff b l),diff]

theorem D_shift [Fintype ι] (b : Module.Basis ι ℝ E) (v : E) (h : ℝ) (hf : Test f) :
    D v h (shift b f) = shift b (D v h f) := by
  have h₀ : D v h (lap b f) = lap b (D v h f) := by
    funext x
    simp only [lap,D,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => congrFun (D_jet b v h [i,i] hf) x
  unfold shift
  rw [← h₀]
  funext x
  simp only [D,Pi.sub_apply]
  ring

theorem D_op [Fintype ι] (b : Module.Basis ι ℝ E) (v : E) (h : ℝ) (hf : Test f) :
    D v h (op b f) = op b (D v h f) := by
  rw [op,D_shift b _ _ (hf.shift b),D_shift b _ _ hf,op]

theorem diff_op [Fintype ι] (b : Module.Basis ι ℝ E) (l : List (ι × ℝ)) (hf : Test f) :
    diff b l (op b f) = op b (diff b l f) := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [diff,ih,D_op b _ _ (hf.diff b l),diff]

/-- A scalar difference is a derivative somewhere on the line, including
negative steps, unless the step is zero. -/
theorem quotient_value {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (h : ℝ) (hh : h ≠ 0) : ∃ t, h⁻¹ * (g h - g 0) = g' t := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  rcases lt_or_gt_of_ne hh with h₁ | h₁
  · obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope g g' h₁ hc.continuousOn (fun t _ => hd t)
    exact ⟨t,by rw [ht,zero_sub,div_neg,← neg_div,neg_sub,div_eq_mul_inv,mul_comm]⟩
  · obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope g g' h₁ hc.continuousOn (fun t _ => hd t)
    exact ⟨t,by rw [ht,sub_zero,div_eq_mul_inv,mul_comm]⟩

theorem line_jet (b : Module.Basis ι ℝ E) (i : ι) (hf : Test f) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • b i)) (jet b [i] f (x + t • b i)) t := by
  have h : HasDerivAt (fun s : ℝ => x + s • b i) (b i) t := by
    simpa using ((hasDerivAt_id' t).smul_const (b i)).const_add x
  exact ((hf.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h

theorem D_bound (b : Module.Basis ι ℝ E) (i : ι) (h : ℝ) (hf : Test f) {A : ℝ}
    (ha : ∀ y, |jet b [i] f y| ≤ A) (x : E) : |D (b i) h f x| ≤ A := by
  by_cases hh : h = 0
  · simpa [D,hh] using (abs_nonneg _).trans (ha x)
  obtain ⟨t,ht⟩ := quotient_value (line_jet b i hf x) h hh
  simp only [zero_smul,add_zero] at ht
  rw [D,ht]
  exact ha _


theorem Test.bounded_diff (hf : Test f) [Fintype ι] (b : Module.Basis ι ℝ E) (k : ℕ) :
    ∃ A : ℝ, ∀ l : List (ι × ℝ), l.length ≤ k → ∀ x, |Bessel.diff b l f x| ≤ A := by
  obtain ⟨M,hM⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  induction k generalizing f M with
  | zero =>
    refine ⟨M,?_⟩
    intro l hl x
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact hM x
  | succ k ih =>
    have h : ∀ i : ι, ∃ A : ℝ, ∀ l : List (ι × ℝ), l.length ≤ k → ∀ x,
        |Bessel.diff b l (Bessel.jet b [i] f) x| ≤ A := by
      intro i
      have hi := hf.jet b [i]
      obtain ⟨N,hN⟩ := hi.2.exists_bound_of_continuous hi.1.continuous
      exact ih hi N hN
    choose A hA using h
    refine ⟨max M (∑ i, |A i|),?_⟩
    intro l hl x
    cases l with
    | nil => exact (hM x).trans (le_max_left _ _)
    | cons p l =>
      have hl' : l.length ≤ k := Nat.le_of_succ_le_succ hl
      rw [Bessel.diff]
      apply D_bound b p.1 p.2 (hf.diff b l)
      intro y
      rw [← diff_jet b _ _ hf]
      exact (hA p.1 l hl' y).trans ((le_abs_self _).trans
        ((Finset.single_le_sum (f := fun i => |A i|) (fun i _ => abs_nonneg _) (Finset.mem_univ p.1)).trans
          (le_max_right _ _)))

variable [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem _root_.MeasureTheory.MemLp.D (hf : MemLp f 2 μ) (v : E) (h : ℝ) :
    MemLp (D v h f) 2 μ :=
  ((hf.comp_measurePreserving (measurePreserving_add_right μ (h • v))).sub hf).const_mul h⁻¹

theorem _root_.MeasureTheory.MemLp.diff (hf : MemLp f 2 μ)
    (b : Module.Basis ι ℝ E) (l : List (ι × ℝ)) : MemLp (diff b l f) 2 μ := by
  induction l with
  | nil => exact hf
  | cons p l ih => exact ih.D _ _


/-- Discrete integration by parts with the opposite step. -/
theorem integral_D_mul (v : E) (h : ℝ) (hu : MemLp u 2 μ) (hf : MemLp f 2 μ) :
    (∫ x, D v h u x * f x ∂μ) = -∫ x, u x * D v (-h) f x ∂μ := by
  have hl : Integrable (fun x => u (x + h • v) * f x) μ :=
    (hu.comp_measurePreserving (measurePreserving_add_right μ (h • v))).integrable_mul hf
  have hr : Integrable (fun x => u x * f (x + (-h) • v)) μ :=
    hu.integrable_mul (hf.comp_measurePreserving (measurePreserving_add_right μ ((-h) • v)))
  have hc : Integrable (fun x => u x * f x) μ := hu.integrable_mul hf
  have he : (∫ x, u (x + h • v) * f x ∂μ) = ∫ x, u x * f (x + (-h) • v) ∂μ := by
    simpa [neg_smul] using integral_add_right_eq_self (μ := μ)
      (fun x => u x * f (x + (-h) • v)) (h • v)
  simp only [D,mul_assoc,mul_left_comm (u _)]
  rw [integral_const_mul,integral_const_mul]
  simp only [sub_mul,mul_sub]
  rw [integral_sub hl hc,he,integral_sub hr hc]
  simp

theorem integral_diff_mul (b : Module.Basis ι ℝ E) (l : List (ι × ℝ))
    (hu : MemLp u 2 μ) (hf : MemLp f 2 μ) :
    (∫ x, diff b l u x * f x ∂μ) = (-1 : ℝ)^l.length *
      ∫ x, u x * diff b (l.reverse.map fun p => (p.1,-p.2)) f x ∂μ := by
  induction l generalizing f with
  | nil => simp [diff]
  | cons p l ih =>
    rw [diff,integral_D_mul _ _ (hu.diff b l) hf,ih (hf.D _ _)]
    simp only [List.length_cons,pow_succ,List.reverse_cons,List.map_append,
      List.map_cons,List.map_nil,diff_append,diff]
    ring

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
