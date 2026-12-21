import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberScaledJets

/-! # Uniform inverse estimates for rescaled local diffeomorphisms -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.FiberSmoothing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {x : E} {M N t : ℝ} {k : ℕ}

theorem differential_jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (M : ℝ) (hm : 0 ≤ M) : ∃ N : ℝ, 1 ≤ N ∧
    ∀ (g : E → E) (h : E → E →L[ℝ] E),
    ContDiffAt ℝ ∞ g 0 → ContDiffAt ℝ ∞ h 0 → g 0 = 0 →
    fderiv ℝ g =ᶠ[𝓝 0] h ∘ g → Jet h 0 n M → Jet g 0 (n+1) N := by
  induction n with
  | zero =>
    refine ⟨max 1 M,le_max_left _ _,?_⟩
    intro g h _ _ hg he hj i hi
    interval_cases i
    · rw [norm_iteratedFDeriv_zero,hg,norm_zero]
      exact hm.trans (le_max_right _ _)
    · rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ 0).eq_of_nhds,
        norm_iteratedFDeriv_zero,Function.comp_apply,hg]
      have hh := hj 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at hh
      exact hh.trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨N,hn,H⟩ := ih
    refine ⟨max N ((n+1).factorial * M * N^(n+1)),hn.trans (le_max_left _ _),?_⟩
    intro g h hg hh hz he hj i hi
    have hu := H g h hg hh hz he (hj.mono (Nat.le_succ _) le_rfl)
    rcases Nat.lt_or_eq_of_le hi with hi|rfl
    · exact (hu _ (Nat.le_of_lt_succ hi)).trans (le_max_left _ _)
    rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ _).eq_of_nhds]
    have ej : Jet h (g 0) (n+1) M := by rwa [hz]
    have eh : ContDiffAt ℝ ∞ h (g 0) := by rwa [hz]
    exact (ej.comp hg eh hu hn hm _ le_rfl).trans (le_max_right _ _)

theorem invertible_near_id [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (ha : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 1/2) : A.IsInvertible := by
  have hi : Function.Injective A.toLinearMap := by
    intro v w e
    change A v = A w at e
    have h := ((A - ContinuousLinearMap.id ℝ E).le_opNorm (v-w)).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    rw [sub_apply,map_sub,e,sub_self,ContinuousLinearMap.id_apply,
      zero_sub,norm_neg] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
    ).toContinuousLinearEquiv,rfl⟩

theorem fderiv_local_inverse [CompleteSpace E] (hf : ContDiffAt ℝ ∞ f (g x))
    (hg : ContDiffAt ℝ ∞ g x) (he : f ∘ g =ᶠ[𝓝 x] id)
    (hi : (fderiv ℝ f (g x)).IsInvertible) :
    fderiv ℝ g =ᶠ[𝓝 x] (ContinuousLinearMap.inverse ∘ fderiv ℝ f) ∘ g := by
  have hp := hg.continuousAt.eventually
    ((hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp))
  have hq := (hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)
  have hu := hg.continuousAt.eventually
    ((hf.fderiv_right (show 1+1 ≤ (∞ : ℕ∞ω) by simp)).continuousAt.eventually hi.eventually_nhds)
  filter_upwards [hp,hq,hu,he.fderiv (𝕜 := ℝ)] with y hy gy iy ey
  rw [fderiv_comp y (hy.differentiableAt one_ne_zero) (gy.differentiableAt one_ne_zero),
    fderiv_id] at ey
  ext v
  have b : fderiv ℝ f (g y) (fderiv ℝ g y v) = v :=
    congrArg (fun A : E →L[ℝ] E => A v) ey
  exact (iy.inverse_apply_self _).symm.trans (congrArg _ b)

/-- The bound for the inverse is independent of the evaluation point and
of the positive scale. A right inverse germ suffices. -/
theorem scaledInverse (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (M : ℝ) (hm : 1 ≤ M) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ (f g : E → E) (x : E) (t : ℝ), 0 < t →
    ContDiffAt ℝ ∞ f (g x) → ContDiffAt ℝ ∞ g x → f ∘ g =ᶠ[𝓝 x] id →
    ‖fderiv ℝ f (g x) - ContinuousLinearMap.id ℝ E‖ ≤ 1/2 →
    ScaledJet f (g x) (k+1) t M → ScaledJet g x (k+1) t N := by
  let K := closedBall (ContinuousLinearMap.id ℝ E) (1/2)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hs : ∀ A ∈ K, ContDiffAt ℝ ∞ ContinuousLinearMap.inverse A := by
    intro A hA
    unfold K at hA
    rw [mem_closedBall,dist_eq_norm] at hA
    exact (invertible_near_id hA).contDiffAt_map_inverse
  obtain ⟨C,hc',H⟩ := compact_jet hc hs k
  obtain ⟨N,hn,HN⟩ := differential_jet E k (k.factorial * C * M^k) (by positivity)
  refine ⟨N,hn,?_⟩
  intro f g x t ht hf hg he hi hj
  let u := zoom f (g x) t
  let v := zoom g x t
  have hu : ContDiffAt ℝ ∞ u 0 := zoom_smooth hf t
  have hv : ContDiffAt ℝ ∞ v 0 := zoom_smooth hg t
  have hz : v 0 = 0 := zoom_zero _ _ _
  have hu' : ContDiffAt ℝ ∞ u (v 0) := by rwa [hz]
  have h0 : fderiv ℝ u 0 ∈ K := by
    unfold K u
    rw [mem_closedBall,dist_eq_norm,(zoom_fderiv hf ht).eq_of_nhds,smul_zero,add_zero]
    exact hi
  have hi' : (fderiv ℝ u (v 0)).IsInvertible := by
    rw [hz]
    apply invertible_near_id
    rw [← dist_eq_norm,← mem_closedBall]; exact h0
  have he' : u ∘ v =ᶠ[𝓝 0] id := by
    unfold u v
    rw [← zoom_comp _ _ _ ht]
    have h : Tendsto (fun z : E => x + t • z) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun z : E => x + t • z) by fun_prop).tendsto 0
    filter_upwards [h.eventually he] with z hz'
    change (f ∘ g) (x + t • z) = x + t • z at hz'
    rw [zoom,hz',he.eq_of_nhds,id_eq,add_sub_cancel_left,inv_smul_smul₀ ht.ne',id_eq]
  have hs' : ContDiffAt ℝ ∞ (fderiv ℝ u) 0 := hu.fderiv_right (by simp)
  refine HN v (ContinuousLinearMap.inverse ∘ fderiv ℝ u)
    hv ((hs _ h0).comp 0 hs') hz (fderiv_local_inverse hu' hv he' hi') ?_
  apply (H _ h0).comp hs' (hs _ h0) _ hm (by positivity)
  intro i hi
  rw [norm_iteratedFDeriv_fderiv]
  exact hj _ (Nat.succ_le_succ hi)

/-- Uniform interior high-derivative bound for Q ∘ f ∘ g where g inverts
a near-identity map e, and Q is any fixed smooth observable on a compact set.
No intermediate derivatives of e or f need to be bounded in advance. -/
theorem fiberInteriorCalculus (E F G : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K' : Set F) (Q : F → G) (hc : IsCompact K')
    (hQ : ∀ y ∈ K', ContDiffAt ℝ ∞ Q y) (k : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K U : Set E), IsCompact K → IsOpen U → K ⊆ U →
    ∀ (f : E → F) (e g : E → E) (x : E) (t : ℝ), 0 < t → t ≤ 1 →
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ e U → ContDiffAt ℝ ∞ g x →
      e ∘ g =ᶠ[𝓝 x] id → ‖fderiv ℝ e (g x) - ContinuousLinearMap.id ℝ E‖ ≤ 1/2 →
      f (g x) ∈ K' → closedBall (g x) ((k:ℝ)^2*t) ⊆ K →
      (∀ y ∈ K, ‖iteratedFDeriv ℝ 1 f y‖ ≤ a) →
      (∀ y ∈ K, ‖iteratedFDeriv ℝ (k+1) f y‖ ≤ a/t^k) →
      (∀ y ∈ K, ‖iteratedFDeriv ℝ 1 e y‖ ≤ a) →
      (∀ y ∈ K, ‖iteratedFDeriv ℝ (k+1) e y‖ ≤ a/t^k) →
      ‖Q (f (g x))‖ ≤ C ∧ ∀ i ≤ k,
      ‖iteratedFDeriv ℝ (i+1) (Q ∘ f ∘ g) x‖ ≤ C/t^i := by
  obtain ⟨A,hA,HA⟩ := compact_jet hc hQ (k+1)
  obtain ⟨B,hB,HB⟩ := scaledInterpolation E k
  have hBa := one_le_mul_of_one_le_of_one_le hB ha
  obtain ⟨N,hN,HN⟩ := scaledInverse E k (B*a) hBa
  let L : ℝ := (k+1).factorial * (B*a) * N^(k+1)
  have hl : 1 ≤ L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.factorial_pos _)) hBa) (one_le_pow₀ hN)
  refine ⟨max A ((k+1).factorial * A * L^(k+1)),hA.trans (le_max_left _ _),?_⟩
  intro K U hK ho hk f e g x t ht ht' hf he hg heq hde hq hx hf₁ hfk he₁ hek
  have hfx := ho.mem_nhds (hk (hx (mem_closedBall_self (by positivity))))
  have h₁ := HB K U hK ho hk F f hf t a ht (by positivity) hf₁ hfk _ hx
  have h₂ := HB K U hK ho hk E e he t a ht (by positivity) he₁ hek _ hx
  have h₃ := HN e g x t ht (he.contDiffAt hfx) hg heq hde h₂
  have h₄ : ScaledJet (f ∘ g) x (k+1) t L :=
    h₁.comp hg (hf.contDiffAt hfx) h₃ ht hN (by positivity)
  have h₅ := (HA _ hq).toScaled (hQ _ hq) ht ht'
  have hfg := (hf.contDiffAt hfx).comp x hg
  have h₆ := h₅.comp (f := f ∘ g) hfg (hQ _ hq) h₄ ht hl (by positivity)
  constructor
  · have h₀ := HA _ hq 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h₀
    exact h₀.trans (le_max_left _ _)
  · intro i hi
    exact (h₆.bound ((hQ _ hq).comp x hfg) ht i hi).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

end NzLean.HolomorphicConnections.FiberSmoothing
