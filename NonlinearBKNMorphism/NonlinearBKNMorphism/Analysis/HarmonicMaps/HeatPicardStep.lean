import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraDecay

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E F G H : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]


/-- A common bound on the time strip, with no condition outside. -/
def WindowBounded (T : ℝ) (u : ℕ → ℝ × E → F) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ExpBound T 0 M (u i)

/-- Uniform Cauchy property on the entire spatial domain of a time strip. -/
def WindowCauchy (T : ℝ) (u : ℕ → ℝ × E → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
    ExpBound T 0 ε (u i - u j)

/-- A bound and a Cauchy estimate for one layer of Picard iteration,
with the coefficient of the highest spatial derivative kept explicit. -/
def PicardStep (T a K : ℝ) (u : ℕ → ℝ × E → F) (v : ℕ → ℝ × E → G) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ i (M : ℝ), 0 ≤ M → ExpBound T a M (u i) →
    ExpBound T a (K*M+C) (v i)) ∧
  (WindowBounded T u → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
    ∀ M : ℝ, 0 ≤ M → ExpBound T a M (u i - u j) →
      ExpBound T a (K*M+ε) (v i - v j))


variable {T a K L M : ℝ} {u : ℕ → ℝ × E → F}
    {v : ℕ → ℝ × E → G} {w : ℕ → ℝ × E → H}

theorem ExpBound.mono_bound {x : ℝ × E → F} (h : ExpBound T a M x)
    (hk : M ≤ K) : ExpBound T a K x :=
  fun p hp => (h p hp).trans hk

theorem ExpBound.change_weight {x : ℝ × E → F} (h : ExpBound T 0 M x) (ha : 0 ≤ a) :
    ExpBound T a M x := by
  intro p hp
  have hw : -a * p.1 ≤ -(0:ℝ) * p.1 :=
    mul_le_mul_of_nonneg_right (neg_le_neg ha) hp.1
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hw) (norm_nonneg _)).trans (h p hp)

theorem ExpBound.unweight {x : ℝ × E → F} (h : ExpBound T a M x) (ha : 0 ≤ a) :
    ExpBound T 0 (Real.exp (a*T) * M) x := by
  intro p hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h p hp) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hp.2 ha])) (norm_nonneg _)

theorem ExpBound.sub_bound {x y : ℝ × E → F} (hx : ExpBound T a M x) (hy : ExpBound T a L y) :
    ExpBound T a (M+L) (x-y) := by
  intro p hp
  rw [Pi.sub_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (hx p hp) (hy p hp)

theorem PicardStep.enlarge (h : PicardStep T a K u v) (hle : K ≤ L) :
    PicardStep T a L u v := by
  obtain ⟨⟨C,hC,h₁⟩,h₂⟩ := h
  refine ⟨⟨C,hC,fun i M hM hm => (h₁ i M hM hm).mono_bound
    (add_le_add (mul_le_mul_of_nonneg_right hle hM) le_rfl)⟩,?_⟩
  intro hv ε hε
  obtain ⟨N,hN⟩ := h₂ hv ε hε
  exact ⟨N,fun i j hi hj M hM hm => (hN i j hi hj M hM hm).mono_bound
    (add_le_add (mul_le_mul_of_nonneg_right hle hM) le_rfl)⟩

theorem PicardStep.bounded (h : PicardStep T a K u v) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hu : WindowBounded T u) : WindowBounded T v := by
  obtain ⟨M,hM,hm⟩ := hu
  obtain ⟨C,hC,hc⟩ := h.1
  exact ⟨Real.exp (a*T) * (K*M+C),by positivity,
    fun i => (hc i M hM ((hm i).change_weight ha)).unweight ha⟩

theorem PicardStep.cauchy (h : PicardStep T a K u v) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hu : WindowBounded T u) (hc : WindowCauchy T u) : WindowCauchy T v := by
  intro ε hε
  let δ := ε / (Real.exp (a*T) * (K+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := h.2 hu δ hd
  obtain ⟨R,hR⟩ := hc δ hd
  refine ⟨max N R,fun i j hi hj => ?_⟩
  have h₁ := hR i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj)
  have h₂ := hN i j ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hj)
    δ hd.le (h₁.change_weight ha)
  apply (h₂.unweight ha).mono_bound
  rw [← add_one_mul,← mul_assoc,mul_div_cancel₀ ε (by positivity : Real.exp (a*T)*(K+1) ≠ 0)]

theorem PicardStep.compose (h : PicardStep T a K u v) (h' : PicardStep T a L v w)
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    PicardStep T a (L*K) u w := by
  obtain ⟨C,hC,hc⟩ := h.1
  obtain ⟨D,hD,hd⟩ := h'.1
  refine ⟨⟨L*C+D,by positivity,?_⟩,?_⟩
  · intro i M hM hm
    apply (hd i (K*M+C) (by positivity) (hc i M hM hm)).mono_bound
    exact le_of_eq (by ring)
  · intro hu ε hε
    let δ := ε / (L+1)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨N,hN⟩ := h.2 hu δ hδ
    obtain ⟨R,hR⟩ := h'.2 (h.bounded ha hK hu) δ hδ
    refine ⟨max N R,fun i j hi hj M hM hm => ?_⟩
    have h₁ := hN i j ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hj) M hM hm
    have h₂ := hR i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj)
      (K*M+δ) (by positivity) h₁
    apply h₂.mono_bound
    have he : (L+1)*δ = ε := mul_div_cancel₀ ε (by positivity)
    linarith


/-- A small weighted leading coefficient suffices on a fixed time strip,
irrespective of the size of the lower-order error bound. -/
theorem PicardStep.iteration (ha : 0 ≤ a) (hK : K ≤ 1/2)
    (h : PicardStep T a K u (fun i => u (i+1)))
    (h₀ : ∃ B : ℝ, 0 ≤ B ∧ ExpBound T a B (u 0)) :
    WindowBounded T u ∧ WindowCauchy T u := by
  obtain ⟨B,hB,hb⟩ := h₀
  obtain ⟨⟨C,hC,hc⟩,hd⟩ := h.enlarge hK
  let R := B + 2*C
  have hr : 0 ≤ R := by unfold R; positivity
  have hbnd (i : ℕ) : ExpBound T a R (u i) := by
    induction i with
    | zero => exact hb.mono_bound (le_add_of_nonneg_right (by positivity))
    | succ i ih => exact (hc i R hr ih).mono_bound (by unfold R; linarith)
  have hu : WindowBounded T u :=
    ⟨Real.exp (a*T)*R,by positivity,fun i => (hbnd i).unweight ha⟩
  refine ⟨hu,?_⟩
  intro ε hε
  let δ := ε / Real.exp (a*T)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := hd hu (δ/4) (by positivity)
  have ht : Tendsto (fun k : ℕ => ((1:ℝ)/2)^k * (R+R)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const (R+R)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (half_pos hδ))).exists
  have hrec (m : ℕ) : ∀ i j, N+m ≤ i → N+m ≤ j →
      ExpBound T a (((1:ℝ)/2)^m * (R+R) + δ/2) (u i - u j) := by
    induction m with
    | zero =>
      intro i j _ _
      exact ((hbnd i).sub_bound (hbnd j)).mono_bound (by simp only [pow_zero,one_mul]; linarith)
    | succ m ih =>
      rintro (_|i) (_|j) hi hj
      · omega
      · omega
      · omega
      have hprev := ih i j (by omega) (by omega)
      have hnew := hN i j (by omega) (by omega) _ (by positivity) hprev
      exact hnew.mono_bound (by rw [pow_succ]; exact le_of_eq (by ring))
  refine ⟨N+k,fun i j hi hj => ?_⟩
  have hw := (hrec k i j hi hj).mono_bound (show ((1:ℝ)/2)^k * (R+R) + δ/2 ≤ δ by
    change ((1:ℝ)/2)^k * (R+R) < δ/2 at hk
    linarith)
  have he := hw.unweight ha
  rwa [show Real.exp (a*T)*δ = ε from mul_div_cancel₀ ε (Real.exp_pos _).ne'] at he

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
