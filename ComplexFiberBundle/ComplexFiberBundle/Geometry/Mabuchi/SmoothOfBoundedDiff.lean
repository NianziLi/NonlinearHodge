import ComplexFiberBundle.Geometry.Mabuchi.BesselDifferenceData
noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform SchwartzMap
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel

set_option maxHeartbeats 2400000

open Real

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Rapid pointwise decay of the Fourier transform gives every moment
needed to differentiate the inverse transform. -/
theorem moments_of_rapid {f : V → ℂ} (hf : Integrable f)
    (hr : ∀ k : ℕ, ∃ C : ℝ, ∀ w, (1 + ‖w‖) ^ k * ‖𝓕 f w‖ ≤ C)
    (n : ℕ) : Integrable (fun w => ‖w‖ ^ n * ‖𝓕 f w‖) := by
  let m := finrank ℝ V + 1
  obtain ⟨C,hC⟩ := hr (m + n)
  have hi : Integrable (fun x : V => (1 + ‖x‖) ^ (-(m : ℝ))) := by
    apply integrable_one_add_norm
    simp [m]
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ V) continuous_fourierChar continuous_inner hf
  apply (hi.const_mul C).mono' (by fun_prop)
  refine Eventually.of_forall fun w => ?_
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (1 + ‖w‖) ^ n * ‖𝓕 f w‖ * (1 + ‖w‖) ^ m := by
      gcongr
      linarith
    _ = (1 + ‖w‖) ^ (m + n) * ‖𝓕 f w‖ := by rw [pow_add]; ring
    _ ≤ C := hC w

private theorem fourier_swap {u v : V → ℂ} (hu : Integrable u) (hv : Integrable v) :
    (∫ x, 𝓕 u x • v x) = ∫ x, u x • 𝓕 v x := by
  have hp : (innerₗ V).flip = innerₗ V := by
    ext x y
    exact real_inner_comm _ _
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    continuous_fourierChar continuous_inner hu hv
  rw [hp] at h
  exact h

private theorem inverse_swap {u v : V → ℂ} (hu : Integrable u) (hv : Integrable v) :
    (∫ x, 𝓕⁻ u x • v x) = ∫ x, u x • 𝓕⁻ v x := by
  have hm : (-innerₗ V).flip = -innerₗ V := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm _ _)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ V)
    continuous_fourierChar continuous_inner.neg hu hv
  rw [hm] at h
  exact h

private theorem test_identity {f : V → ℂ} (hf : Integrable f)
    (hF : Integrable (𝓕 f)) (φ : 𝓢(V, ℂ)) :
    ∫ x, φ x • f x = ∫ x, φ x • (𝓕⁻ (𝓕 f) x) := by
  have h₁ := fourier_swap (𝓕⁻ φ).integrable hf
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq] at h₁
  have h₂ := inverse_swap φ.integrable hF
  rw [← SchwartzMap.fourierInv_coe] at h₂
  exact h₁.trans h₂

/-- No pointwise continuity of the original integrable function is needed.
Test Fourier inversion against compactly supported smooth functions. -/
theorem smooth_of_rapid {f : V → ℂ} (hf : Integrable f)
    (hr : ∀ k : ℕ, ∃ C : ℝ, ∀ w, (1 + ‖w‖) ^ k * ‖𝓕 f w‖ ≤ C) :
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ f =ᵐ[volume] g := by
  have hF : Integrable (𝓕 f) := by
    apply (integrable_norm_iff (f := 𝓕 f) ?_).mp
    · simpa using moments_of_rapid hf hr 0
    · have hc : Continuous (𝓕 f) :=
        VectorFourier.fourierIntegral_continuous (L := innerₗ V) continuous_fourierChar continuous_inner hf
      exact hc.aestronglyMeasurable
  have hs : ContDiff ℝ ∞ (𝓕 (𝓕 f)) :=
    Real.contDiff_fourier (N := ⊤) fun n _ => moments_of_rapid hf hr n
  have hi : ContDiff ℝ ∞ (𝓕⁻ (𝓕 f)) := by
    have he : 𝓕⁻ (𝓕 f) = fun w => 𝓕 (𝓕 f) (-w) := funext (fourierInv_eq_fourier_neg _)
    rw [he]
    exact hs.comp contDiff_neg
  refine ⟨_,hi,ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable
    hi.continuous.locallyIntegrable ?_⟩
  intro φ hφ hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hφ' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  simpa [Complex.real_smul] using test_identity hf hF (hc'.toSchwartzMap hφ')

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform SchwartzMap
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel

set_option maxHeartbeats 2400000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Fintype ι] [FiniteDimensional ℝ E] in
private theorem diff_mem_two {f : E → ℝ} (hf : MemLp f 2 μ) (l : List (ι × ℝ)) :
    MemLp (diff b l f) 2 μ := by
  induction l with
  | nil => exact hf
  | cons p l ih =>
    exact ((ih.comp_measurePreserving (measurePreserving_add_right μ (p.2 • b p.1))).sub
      ih).const_mul p.2⁻¹

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem diff_outside {f : E → ℝ} {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → f x = 0)
    (l : List (ι × ℝ)) (hs : ∀ p ∈ l, |p.2| ≤ 1) (x : E)
    (hx : R + l.length * (∑ i, ‖b i‖) ≤ ‖x‖) : diff b l f x = 0 := by
  induction l generalizing x with
  | nil => exact hR x (by simpa using hx)
  | cons p l ih =>
    let B := ∑ i, ‖b i‖
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hp : ‖p.2 • b p.1‖ ≤ B := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hs p (by simp))).trans ?_
      exact Finset.single_le_sum (f := fun i => ‖b i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ p.1)
    have hs' : ∀ q ∈ l, |q.2| ≤ 1 := fun q hq => hs q (List.mem_cons_of_mem _ hq)
    have he : R + (l.length : ℝ) * B + B ≤ ‖x‖ := by
      simpa [List.length_cons,add_mul,add_assoc,B] using hx
    have ht : R + (l.length : ℝ) * B ≤ ‖x + p.2 • b p.1‖ := by
      have hu := norm_sub_le (x + p.2 • b p.1) (p.2 • b p.1)
      rw [add_sub_cancel_right] at hu
      linarith
    rw [diff,D,ih hs' _ ht,ih hs' x ((le_add_of_nonneg_right hB).trans he),sub_self,mul_zero]

/-- Up to a fixed order all differences have a common compact support bound.
Hölder against its indicator upgrades uniform L² bounds to uniform L¹ bounds. -/
theorem diff_integral_bound {f : E → ℝ} (hc : HasCompactSupport f) (hf : MemLp f 2 μ)
    {k : ℕ} {C : ℝ} (hb : BoundedDiff b μ f k C) :
    ∃ A : ℝ, ∀ l : List (ι × ℝ), l.length ≤ k → (∀ p ∈ l, |p.2| ≤ 1) →
      Integrable (diff b l f) μ ∧ (∫ x, ‖diff b l f x‖ ∂μ) ≤ A := by
  obtain ⟨R,_,hR⟩ := hc.exists_pos_le_norm
  let B := ∑ i, ‖b i‖
  let K := Metric.closedBall (0 : E) (R + k * B)
  let χ : E → ℝ := K.indicator fun _ => (1 : ℝ)
  have hχ : MemLp χ 2 μ :=
    memLp_indicator_const 2 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet 1
      (.inr (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ⟨lpNorm χ 2 μ * C,fun l hl hs => ?_⟩
  let u := diff b l f
  have hu : MemLp u 2 μ := diff_mem_two b μ hf l
  have he : χ • u = u := by
    funext x
    by_cases h : x ∈ K
    · simp [χ,h]
    · have hx : R + (k : ℝ) * B ≤ ‖x‖ := by
        simp [K,Metric.mem_closedBall] at h
        exact h.le
      have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hz : u x = 0 := diff_outside b hR l hs x (le_trans (by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hB) hx)
      simp [hz]
  have h₁ : MemLp u 1 μ := he ▸ (show MemLp (χ • u) 1 μ from hχ.smul hu)
  refine ⟨(memLp_one_iff_integrable).mp h₁,?_⟩
  change (∫ x, ‖u x‖ ∂μ) ≤ _
  rw [← lpNorm_one_eq_integral_norm hu.aestronglyMeasurable]
  have hle := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    hχ.aestronglyMeasurable hu.aestronglyMeasurable
  rw [he] at hle
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hχ.eLpNorm_ne_top hu.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (hb l hl hs) lpNorm_nonneg)

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform SchwartzMap
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Complex Fourier coordinates for a real function after a linear change of chart. -/
def lifted (e : E ≃L[ℝ] V) (f : E → ℝ) (w : V) : ℂ := f (e.symm w)

theorem lifted_bound (e : E ≃L[ℝ] V)
    {f : E → ℝ} (hc : HasCompactSupport f) (hf : MemLp f 2 μ)
    {k : ℕ} {C : ℝ} (hb : BoundedDiff b μ f k C) :
    ∃ A : ℝ, ∀ l : List (ι × ℝ), l.length ≤ k → (∀ p ∈ l, |p.2| ≤ 1) →
      Integrable (lifted e (diff b l f)) ∧ (∫ x, ‖lifted e (diff b l f) x‖) ≤ A := by
  obtain ⟨B,hB⟩ := diff_integral_bound b μ hc hf hb
  let ν := volume.map e.symm
  let c := Measure.addHaarScalarFactor ν μ
  have hν : ν = c • μ := Measure.isAddLeftInvariant_eq_smul ν μ
  refine ⟨(c : ℝ) * B,fun l hl hs => ?_⟩
  let u := diff b l f
  obtain ⟨hu,h'⟩ := hB l hl hs
  have hu' : Integrable u ν := by
    rw [hν]
    exact hu.smul_measure_nnreal
  have hi : Integrable (fun y => u (e.symm y)) :=
    (e.symm.toHomeomorph.measurableEmbedding.integrable_map_iff).mp hu'
  refine ⟨hi.ofReal,?_⟩
  calc
    _ = ∫ y, ‖u (e.symm y)‖ := by simp [lifted,u]
    _ = ∫ x, ‖u x‖ ∂ν := (integral_map e.symm.continuous.aemeasurable
      hu'.norm.aestronglyMeasurable).symm
    _ = (c : ℝ) * (∫ x, ‖u x‖ ∂μ) := by
      rw [hν,integral_smul_nnreal_measure]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left h' c.coe_nonneg

omit [FiniteDimensional ℝ E] in
theorem return_to_chart (e : E ≃L[ℝ] V) (f : E → ℝ)
    {g : V → ℂ} (hg : ContDiff ℝ ∞ g) (he : lifted e f =ᵐ[volume] g) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ f =ᵐ[μ] G := by
  have ha : lifted e f =ᵐ[μ.map e] g := by
    rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) volume]
    exact Measure.ae_smul_measure he _
  refine ⟨fun x => (g (e x)).re,Complex.reCLM.contDiff.comp (hg.comp e.contDiff),?_⟩
  filter_upwards [e.toHomeomorph.measurableEmbedding.ae_map_iff.mp ha] with x hx
  simpa [lifted] using congrArg Complex.re hx

open Real

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem shift_multiplier (e : E ≃L[ℝ] V) (u : E → ℝ)
    (hu : Integrable (lifted e u)) (v : E) (w : V)
    (a : ℝ) (ha : ⟪e v,w⟫ = a) (hne : a ≠ 0) :
    ‖𝓕 (lifted e (D v (2*a)⁻¹ u)) w‖ = (4 * |a|) * ‖𝓕 (lifted e u) w‖ := by
  let t := (2*a)⁻¹ • e v
  let F := lifted e u
  let G := F ∘ fun y => y + t
  have ht : ⟪t,w⟫ = 1 / 2 := by
    dsimp [t]
    rw [real_inner_smul_left, ha]
    field_simp
  have hh : (𝐞 (1/2) : ℂ) = -1 := by
    rw [Real.fourierChar_apply, show 2 * π * (1 / 2) = π by ring, Complex.exp_pi_mul_I]
  have hG : 𝓕 G w = -𝓕 F w := by
    have h : 𝓕 G w = 𝐞 ⟪t,w⟫ • 𝓕 F w :=
      congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ V) F t) w
    rw [h,ht,Circle.smul_def,hh,neg_one_smul]
  have hsub : 𝓕 (G - F) w = 𝓕 G w - 𝓕 F w := by
    have hg : Integrable G := hu.comp_add_right t
    simp only [Real.fourier_eq,Pi.sub_apply,smul_sub]
    rw [integral_sub ((Real.fourierIntegral_convergent_iff w).mpr hg)
      ((Real.fourierIntegral_convergent_iff w).mpr hu)]
  have he : lifted e (D v (2*a)⁻¹ u) = ((2*a : ℝ) : ℂ) • (G - F) := by
    funext y
    simp [lifted,D,G,F,t]
  have hm : 𝓕 (lifted e (D v (2*a)⁻¹ u)) w = ((-4*a : ℝ) : ℂ) * 𝓕 F w := by
    rw [he]
    have h : 𝓕 (((2*a : ℝ) : ℂ) • (G - F)) = ((2*a : ℝ) : ℂ) • 𝓕 (G - F) :=
      VectorFourier.fourierIntegral_const_smul 𝐞 volume (innerₗ V) _ _
    rw [h,Pi.smul_apply,hsub,hG,smul_eq_mul]
    push_cast
    ring
  rw [hm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  norm_num [F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
private theorem coordinate_bound (e : E ≃L[ℝ] V) {f : E → ℝ} {k : ℕ} {A : ℝ}
    (hA : ∀ l : List (ι × ℝ), l.length ≤ k → (∀ p ∈ l, |p.2| ≤ 1) →
      Integrable (lifted e (diff b l f)) ∧ (∫ x, ‖lifted e (diff b l f) x‖) ≤ A)
    (w : V) (i : ι) (a : ℝ) (ha : ⟪e (b i),w⟫ = a) (ha' : 1 ≤ |a|) :
    (4 * |a|) ^ k * ‖𝓕 (lifted e f) w‖ ≤ A := by
  have hne : a ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one ha')
  let p : ι × ℝ := (i, (2*a)⁻¹)
  have hp : |p.2| ≤ 1 := by
    change |(2*a)⁻¹| ≤ 1
    rw [abs_inv,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact inv_le_one_of_one_le₀ (by linarith)
  let l := fun m => List.replicate m p
  have hh (m : ℕ) (hm : m ≤ k) := hA (l m) (by simpa [l] using hm)
    (fun q hq => by rw [(List.eq_of_mem_replicate hq)]; exact hp)
  have hx (m : ℕ) (hm : m ≤ k) :
      ‖𝓕 (lifted e (diff b (l m) f)) w‖ = (4 * |a|) ^ m * ‖𝓕 (lifted e f) w‖ := by
    induction m with
    | zero => simp [l,diff]
    | succ m ih =>
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      rw [show l (m+1) = p :: l m from List.replicate_succ, diff]
      rw [shift_multiplier e _ (hh m hm').1 (b i) w a ha hne,ih hm',pow_succ']
      ring
  rw [← hx k le_rfl]
  exact (Real.norm_fourier_le_integral_norm _ w).trans (hh k le_rfl).2

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
private theorem high_coordinate (B : OrthonormalBasis ι ℝ V) (w : V)
    (hw : (Fintype.card ι : ℝ) < ‖w‖) :
    ∃ i, 1 ≤ |⟪B i,w⟫| ∧ ‖w‖ ≤ (Fintype.card ι : ℝ) * |⟪B i,w⟫| := by
  have hsum : ‖w‖ ≤ ∑ i, |⟪B i,w⟫| := by
    calc
      _ = ‖∑ i, ⟪B i,w⟫ • B i‖ := by rw [B.sum_repr']
      _ ≤ ∑ i, ‖⟪B i,w⟫ • B i‖ := norm_sum_le _ _
      _ = _ := by simp [norm_smul, B.norm_eq_one]
  have hne : ∃ i, 1 < |⟪B i,w⟫| := by
    by_contra! h
    have h' : ∑ i, |⟪B i,w⟫| ≤ ∑ _i : ι, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => h i)
    exact hw.not_ge (hsum.trans (by simpa using h'))
  obtain ⟨j,hj⟩ := hne
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |⟪B i,w⟫|)
    ⟨j,Finset.mem_univ _⟩
  refine ⟨i,hj.le.trans (hi j (Finset.mem_univ _)),hsum.trans ?_⟩
  simpa using (Finset.sum_le_sum hi)

/-- All orders of local coordinate differences of a compactly supported
L² function suffice to recover a smooth representative. -/
theorem smooth_of_boundedDiff (f : E → ℝ) (hc : HasCompactSupport f)
    (hf : MemLp f 2 μ) (hb : ∀ k : ℕ, ∃ C : ℝ, BoundedDiff b μ f k C) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ f =ᵐ[μ] g := by
  classical
  let V := EuclideanSpace ℝ ι
  let B : OrthonormalBasis ι ℝ V := EuclideanSpace.basisFun ι ℝ
  let e : E ≃L[ℝ] V := (b.equiv B.toBasis (Equiv.refl _)).toContinuousLinearEquiv
  have he (i : ι) : e (b i) = B i := by simp [e]
  have hL (k : ℕ) := lifted_bound b μ e hc hf (hb k).choose_spec
  have hi : Integrable (lifted e f) :=
    ((hL 0).choose_spec [] le_rfl (by simp)).1
  suffices hr : ∀ k : ℕ, ∃ C : ℝ, ∀ w, (1 + ‖w‖) ^ k * ‖𝓕 (lifted e f) w‖ ≤ C by
    obtain ⟨g,hg,hg'⟩ := smooth_of_rapid hi hr
    exact return_to_chart μ e f hg hg'
  intro k
  obtain ⟨A,hA⟩ := hL k
  let d : ℝ := Fintype.card ι
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨(1 + d) ^ k * A,fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ d
  · have h0 : ‖𝓕 (lifted e f) w‖ ≤ A :=
      (Real.norm_fourier_le_integral_norm _ w).trans ((hA [] (Nat.zero_le _) (by simp)).2)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) h0
      (norm_nonneg _) (by positivity)
  obtain ⟨i,h₁,h₂⟩ := high_coordinate B w (lt_of_not_ge hw)
  let a := ⟪B i,w⟫
  have h₃ : (4 * |a|) ^ k * ‖𝓕 (lifted e f) w‖ ≤ A :=
    coordinate_bound b e hA w i a (by rw [he]) h₁
  have hw' : 1 + ‖w‖ ≤ (1 + d) * (4 * |a|) := by
    change 1 ≤ |a| at h₁
    change ‖w‖ ≤ d * |a| at h₂
    nlinarith [mul_nonneg hd (abs_nonneg a)]
  calc
    _ ≤ ((1 + d) * (4 * |a|)) ^ k * ‖𝓕 (lifted e f) w‖ := by gcongr
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left h₃ (by positivity)

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
