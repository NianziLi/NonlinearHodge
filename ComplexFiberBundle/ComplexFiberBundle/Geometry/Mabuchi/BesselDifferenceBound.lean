import ComplexFiberBundle.Geometry.Mabuchi.BesselDifference
import ComplexFiberBundle.Geometry.Mabuchi.BesselJet

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel

set_option maxHeartbeats 2400000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u f : E → ℝ}

variable [MeasurableSpace E] {μ : Measure E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem integral_pair_L2 (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) :
    (∫ x, f x * u x ∂μ) = inner ℝ (hf.toLp f) (hu.toLp u) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hu.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem integral_pair_bound (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) :
    (∫ x, f x * u x ∂μ) ≤ lpNorm f 2 μ * lpNorm u 2 μ := by
  rw [integral_pair_L2 hf hu]
  have h := norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) (hu.toLp u)
  rw [Real.norm_eq_abs,Lp.norm_toLp,Lp.norm_toLp] at h
  exact (le_abs_self _).trans h

variable [BorelSpace E] [μ.IsAddHaarMeasure]

private theorem translation_pair_deriv (b : Module.Basis ι ℝ E) (i : ι)
    (hf : Test f) (hu : Test u) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, f (x + s • b i) * u x ∂μ)
      (∫ x, jet b [i] f (x + t • b i) * u x ∂μ) t := by
  let F : ℝ → E → ℝ := fun s x => f (x + s • b i) * u x
  let G : ℝ → E → ℝ := fun s x => jet b [i] f (x + s • b i) * u x
  have hd := hf.jet b [i]
  obtain ⟨C,hC⟩ := hd.2.exists_bound_of_continuous hd.1.continuous
  have hm (s : ℝ) : Integrable (F s) μ :=
    ((hf.memLp μ).comp_measurePreserving (measurePreserving_add_right μ (s • b i))).integrable_mul
      (hu.memLp μ)
  have hn : Integrable (G t) μ :=
    ((hd.memLp μ).comp_measurePreserving (measurePreserving_add_right μ (t • b i))).integrable_mul
      (hu.memLp μ)
  have hb : Integrable (fun x => C * ‖u x‖) μ :=
    (hu.1.continuous.integrable_of_hasCompactSupport hu.2).norm.const_mul C
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (x₀ := t) univ_mem (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    (hm t) hn.aestronglyMeasurable ?_ hb ?_).2
  · exact Eventually.of_forall fun x s _ => by
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · exact Eventually.of_forall fun x s _ => (line_jet b i hf x s).mul_const (u x)

/-- The divided difference of the translation pairing is an exact
pairing with a translated derivative. -/
theorem integral_D_mean (b : Module.Basis ι ℝ E) (i : ι) (h : ℝ) (hh : h ≠ 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Test f) (hu : Test u) :
    ∃ t : ℝ, (∫ x, D (b i) h f x * u x ∂μ) = ∫ x, jet b [i] f (x + t • b i) * u x ∂μ := by
  obtain ⟨t,ht⟩ := quotient_value (translation_pair_deriv (μ := μ) b i hf hu) h hh
  refine ⟨t,?_⟩
  have hm : Integrable (fun x => f (x + h • b i) * u x) μ :=
    ((hf.memLp μ).comp_measurePreserving (measurePreserving_add_right μ (h • b i))).integrable_mul
      (hu.memLp μ)
  have hn : Integrable (fun x => f x * u x) μ := (hf.memLp μ).integrable_mul (hu.memLp μ)
  simp only [zero_smul,add_zero] at ht
  simp only [D,mul_assoc]
  rw [integral_const_mul]
  simp only [sub_mul]
  rw [integral_sub hm hn,ht]

/-- The L² norm of a single difference quotient is bounded by the L²
norm of the derivative uniformly in the step, positive or negative. -/
theorem lpNorm_D_le (b : Module.Basis ι ℝ E) (i : ι) (h : ℝ)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Test f) :
    lpNorm (D (b i) h f) 2 μ ≤ lpNorm (jet b [i] f) 2 μ := by
  by_cases hh : h = 0
  · have he : D (b i) h f = 0 := by funext x; simp [D,hh]
    rw [he,lpNorm_zero]
    exact lpNorm_nonneg
  let v := D (b i) h f
  have hv := hf.D (b i) h
  have hm : MemLp v 2 μ := hv.memLp μ
  have hd := (hf.jet b [i]).memLp μ
  obtain ⟨t,ht⟩ := integral_D_mean b i h hh μ hf hv
  have hshift := measurePreserving_add_right μ (t • b i)
  have hnorm : lpNorm ((jet b [i] f) ∘ (fun x => x + t • b i)) 2 μ = lpNorm (jet b [i] f) 2 μ :=
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hd.aestronglyMeasurable hshift)
  have he : lpNorm v 2 μ * lpNorm v 2 μ ≤ lpNorm (jet b [i] f) 2 μ * lpNorm v 2 μ := by
    calc
      _ = ∫ x, v x * v x ∂μ := by
        rw [integral_pair_L2 hm hm,real_inner_self_eq_norm_sq,pow_two,Lp.norm_toLp]
        rfl
      _ = ∫ x, jet b [i] f (x + t • b i) * v x ∂μ := ht
      _ ≤ _ := by
        rw [← hnorm]
        exact integral_pair_bound (hd.comp_measurePreserving hshift) hm
  rcases (lpNorm_nonneg (f := v) (p := 2) (μ := μ)).eq_or_lt with hz | hz
  · exact hz.symm.le.trans lpNorm_nonneg
  · exact le_of_mul_le_mul_right he hz

/-- Arbitrary mixed coordinate differences on compactly supported
smooth functions, with no restriction on the independent step sizes. -/
theorem lpNorm_diff_le (b : Module.Basis ι ℝ E) (l : List (ι × ℝ))
    (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Test f) :
    lpNorm (diff b l f) 2 μ ≤ lpNorm (jet b (l.map Prod.fst) f) 2 μ := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [diff]
    refine (lpNorm_D_le b p.1 p.2 μ (hf.diff b l)).trans ?_
    rw [← diff_jet b _ _ hf]
    rw [List.map_cons,jet_cons b p.1 (l.map Prod.fst),jet_comm b hf p.1 (l.map Prod.fst)]
    exact ih (hf.jet b [p.1])

/-- Every test has uniform L² bounds at each finite difference order. -/
theorem Test.exists_boundedDiff (hf : Test f) [Fintype ι] (b : Module.Basis ι ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℕ) :
    ∃ C : ℝ, BoundedDiff b μ f k C := by
  induction k generalizing f with
  | zero =>
    refine ⟨lpNorm f 2 μ,?_⟩
    intro l hl _
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact le_rfl
  | succ k ih =>
    choose C hC using fun i : ι => ih (hf.jet b [i])
    refine ⟨max (lpNorm f 2 μ) (∑ i, |C i|),?_⟩
    intro l hl hh
    cases l with
    | nil => exact le_max_left _ _
    | cons p l =>
      have hl' : l.length ≤ k := Nat.le_of_succ_le_succ hl
      rw [Bessel.diff]
      refine (lpNorm_D_le b p.1 p.2 μ (hf.diff b l)).trans ?_
      rw [← diff_jet b _ _ hf]
      exact (hC p.1 l hl' (fun q hq => hh q (List.mem_cons_of_mem _ hq))).trans
        ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |C i|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ p.1)).trans (le_max_right _ _)))

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
