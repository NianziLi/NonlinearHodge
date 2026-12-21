import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFinitePicardStep
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoupledVolterraSolution

open scoped BoundedContinuousFunction
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F J ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]


section UniformIteration

variable {X Y Z ι' : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [Fintype ι']

private theorem picard_tendsto {M : ℝ} (hM : 0 ≤ M) {G : X → X}
    (hg : ‖G 0‖ ≤ M)
    (hcon : ∀ x y : X, ‖x‖ ≤ 2*M+1 → ‖y‖ ≤ 2*M+1 → ‖G x - G y‖ ≤ ‖x-y‖/2)
    {u : X} (hu : ‖u‖ ≤ 2*M+1) (hfix : u = G u) :
    ∃ v : ℕ → X, v 0 = 0 ∧ (∀ k, v (k+1) = G (v k)) ∧
      (∀ k, ‖v k‖ ≤ 2*M+1) ∧ Tendsto v atTop (𝓝 u) := by
  let v (k : ℕ) := G^[k] 0
  have hs (k : ℕ) : v (k+1) = G (v k) := Function.iterate_succ_apply' G k 0
  have hv (k : ℕ) : ‖v k‖ ≤ 2*M+1 := by
    induction k with
    | zero => change ‖(0:X)‖ ≤ _; rw [norm_zero]; positivity
    | succ k ih =>
      rw [hs]
      have hh := hcon (v k) 0 ih (by rw [norm_zero]; positivity)
      rw [sub_zero] at hh
      linarith [norm_le_norm_sub_add (G (v k)) (G 0)]
  refine ⟨v,rfl,hs,hv,?_⟩
  have hd (k : ℕ) : ‖v k - u‖ ≤ (1/2:ℝ)^k * ‖u‖ := by
    induction k with
    | zero => change ‖(0:X)-u‖ ≤ _; simp
    | succ k ih =>
      have hh := hcon (v k) u (hv k) hu
      rw [← hfix] at hh
      rw [hs,pow_succ]
      linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_const ‖u‖
  rw [zero_mul] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) hd ht)

private theorem picard_fields
    {M L C δ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ ∀ T, 0 < T → T ≤ T₀ →
      ∀ N : ι' → X → Z → Y, (∀ i, Continuous (Function.uncurry (N i))) →
      (∀ i x, ‖N i x 0‖ ≤ M) →
      (∀ i x y z, ‖y‖ ≤ δ → ‖z‖ ≤ δ → ‖N i x y - N i x z‖ ≤ L*‖y-z‖) →
      ∀ P : (ι' → (ℝ × X) →ᵇ Y) → (ι' → (ℝ × X) →ᵇ Z),
      P 0 = 0 → (∀ u v, ‖P u - P v‖ ≤ C*Real.sqrt T*‖u-v‖) →
      ∀ u : ι' → (ℝ × X) →ᵇ Y, ‖u‖ ≤ 2*M+1 → (∀ i p, u i p = N i p.2 (P u i p)) →
      ∃ v : ℕ → ι' → (ℝ × X) →ᵇ Y, v 0 = 0 ∧
        (∀ k i p, v (k+1) i p = N i p.2 (P (v k) i p)) ∧
        (∀ k, ‖v k‖ ≤ 2*M+1) ∧ Tendsto v atTop (𝓝 u) := by
  obtain ⟨t₀,ht₀,h⟩ := correction_window C L M hδ
  refine ⟨min 1 t₀,lt_min zero_lt_one ht₀,min_le_left _ _,?_⟩
  intro T hT ht N hn hm hl P hP hp U hU hfix
  obtain ⟨_,hs,hk⟩ := h T hT (ht.trans (min_le_right _ _))
  have hsmall : L*(C*Real.sqrt T) ≤ 1/2 := by
    have h₁ : 0 ≤ L*(C*T) := by positivity
    have h₂ : 0 ≤ C * Real.sqrt T := by positivity
    linarith
  let R := 2*M+1
  have hr : 0 ≤ R := by unfold R; positivity
  have h₁ (u : ι' → (ℝ × X) →ᵇ Y) : ‖P u‖ ≤ C*Real.sqrt T*‖u‖ := by
    simpa only [hP,sub_zero] using hp u 0
  have h₂ (u : ι' → (ℝ × X) →ᵇ Y) (hu : ‖u‖ ≤ R) : ‖P u‖ ≤ δ :=
    (h₁ u).trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans hs)
  have h₃ (u : ι' → (ℝ × X) →ᵇ Y) (hu : ‖u‖ ≤ R) (i : ι') (p : ℝ × X) :
      ‖P u i p‖ ≤ δ :=
    ((P u i).norm_coe_le_norm p).trans ((norm_le_pi_norm _ _).trans (h₂ u hu))
  have hex (u : ι' → (ℝ × X) →ᵇ Y) (i : ι') :
      ∃ f : (ℝ × X) →ᵇ Y, ‖u‖ ≤ R → ∀ p, f p = N i p.2 (P u i p) := by
    by_cases hu : ‖u‖ ≤ R
    · have hc : Continuous (fun p => N i p.2 (P u i p)) :=
        (hn i).comp (continuous_snd.prodMk (P u i).continuous)
      have hb (p : ℝ × X) : ‖N i p.2 (P u i p)‖ ≤ L*δ + M := by
        have hh := hl i p.2 _ 0 (h₃ u hu i p) (by simpa using hδ.le)
        rw [sub_zero] at hh
        exact (norm_le_norm_sub_add _ (N i p.2 0)).trans (add_le_add
          (hh.trans (mul_le_mul_of_nonneg_left (h₃ u hu i p) hL)) (hm i p.2))
      exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc _ hb,fun _ _ => rfl⟩
    · exact ⟨0,fun h' => False.elim (hu h')⟩
  choose G hG using hex
  have hg : ‖G 0‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM).mpr fun i =>
      BoundedContinuousFunction.norm_le_of_nonempty.mpr fun p => ?_
    rw [hG _ i (by simpa using hr),hP]
    exact hm i p.2
  have hcon (x y : ι' → (ℝ × X) →ᵇ Y) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖G x - G y‖ ≤ ‖x-y‖/2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      BoundedContinuousFunction.norm_le_of_nonempty.mpr fun p => ?_
    change ‖G x i p - G y i p‖ ≤ _
    rw [hG x i hx,hG y i hy]
    have hv : ‖P x i p - P y i p‖ ≤ C*Real.sqrt T*‖x-y‖ :=
      (((P x-P y) i).norm_coe_le_norm p).trans ((norm_le_pi_norm _ _).trans (hp x y))
    refine (hl i _ _ _ (h₃ _ hx _ _) (h₃ _ hy _ _)).trans
      ((mul_le_mul_of_nonneg_left hv hL).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x-y))]
  have he : U = G U := by
    funext i
    exact BoundedContinuousFunction.ext fun p => (hfix i p).trans (hG U i hU p).symm
  obtain ⟨v,hv,hs',hb,ht'⟩ := picard_tendsto hM hg hcon hU he
  refine ⟨v,hv,?_,hb,ht'⟩
  intro k i p
  rw [hs',hG (v k) i (hb k)]


/-- Norm convergence supplies the zeroth-order strip estimates for all
components at once. -/
theorem windowStack_convergence {u : ℕ → ι' → (ℝ × X) →ᵇ Y}
    {v : ι' → (ℝ × X) →ᵇ Y} {R : ℝ} (hR : 0 ≤ R) (hb : ∀ k, ‖u k‖ ≤ R)
    (hu : Tendsto u atTop (𝓝 v)) (T : ℝ) :
    WindowBounded T (chartStack (fun k i => ⇑(u k i))) ∧
    WindowCauchy T (chartStack (fun k i => ⇑(u k i))) := by
  constructor
  · refine ⟨R,hR,fun k p _ => ?_⟩
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,chartStack]
    exact ((u k p.2.1).norm_coe_le_norm _).trans ((norm_le_pi_norm _ _).trans (hb k))
  · intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq ε hε
    refine ⟨N,fun k l hk hl p _ => ?_⟩
    have h := (hN k hk l hl).le
    rw [dist_eq_norm] at h
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,Pi.sub_apply,chartStack]
    exact (((u k-u l) p.2.1).norm_coe_le_norm (p.1,p.2.2)).trans
      ((norm_le_pi_norm _ _).trans h)

end UniformIteration


section Norm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem picard_linear_control (G : X →L[ℝ] X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖G x - G y‖ ≤ K * ‖x-y‖ :=
  ⟨‖G‖,norm_nonneg _,fun x y => by rw [← map_sub]; exact G.le_opNorm _⟩

end Norm


/-- Picard iterates starting from zero and converging to each small
solution of the chart system. The threshold is uniform over reactions. -/
theorem coupledPicardUniform (e : OrthonormalBasis ι ℝ E)
    (A : J → E → E ≃L[ℝ] E) (b : J → E → E) {L : J → ℝ} (hL : ∀ i, 1 ≤ L i)
    (ha : ∀ i x, ‖(A i x).toContinuousLinearMap‖ ≤ L i)
    (hi : ∀ i x, ‖(A i x).symm.toContinuousLinearMap‖ ≤ L i)
    (hl : ∀ i x y, ‖(A i x).toContinuousLinearMap - (A i y).toContinuousLinearMap‖ ≤ L i * ‖x-y‖)
    (hb : ∀ i x, ‖b i x‖ ≤ L i) (hc : ∀ i, Continuous (b i))
    (center : J → E) (r : J → ℝ) (hr : ∀ i, 0 < r i)
    (B : J → J → E → HeatJet E F →L[ℝ] HeatJet E F) (φ : J → J → E → E)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) (ball (center i) (3*r i)))
    (hφ : ∀ i j x, x ∈ ball (center i) (3*r i) → B i j x ≠ 0 → ContinuousAt (φ i j) x)
    {m l δ : ℝ} (hδ : 0 < δ) (hm₀ : 0 ≤ m) (hl₀ : 0 ≤ l) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ T₁ ≤ 1 ∧
      ∀ T, 0 < T → T ≤ T₁ → ∀ N : J → E → HeatJet E F → F,
      (∀ i, Continuous (Function.uncurry (N i))) →
      (∀ i x, ‖N i x 0‖ ≤ m) →
      (∀ i x y z, ‖y‖ ≤ δ → ‖z‖ ≤ δ → ‖N i x y - N i x z‖ ≤ l * ‖y-z‖) →
      (∀ i x, x ∉ ball (center i) (2*r i) → ∀ z, N i x z = 0) →
      ∀ u : J → (ℝ × E) →ᵇ F, ‖u‖ ≤ 2*m+1 → CoupledSourceEquation e A b B φ N T u →
      ∃ v : ℕ → J → (ℝ × E) →ᵇ F, v 0 = 0 ∧
        (∀ k i t x, v (k+1) i (t,x) = N i x
          (∑ j, B i j x (frozenJet e (A j) (b j) T (v k j) (t,φ i j x)))) ∧
        (∀ k, ‖v k‖ ≤ 2*m+1) ∧ Tendsto v atTop (𝓝 u) := by
  obtain ⟨η,G,hη,_,hG⟩ := heatJetRebuild center r hr B φ hB hφ
  obtain ⟨K,hK,hk⟩ := picard_linear_control (X := J → (ℝ × E) →ᵇ HeatJet E F) G
  obtain ⟨C,hC,h⟩ := finiteVolterraJets (F := F) e A b hL ha hi hl hb hc
  obtain ⟨T₀,h₀,h₀',hs⟩ := picard_fields (X := E) (Y := F)
    (ι' := J) (Z := HeatJet E F) hδ hm₀ hl₀ (mul_nonneg hK hC)
  refine ⟨T₀,h₀,h₀',?_⟩
  intro T hT ht N hN hm hl' hN₀ U hU heq
  obtain ⟨W,hw₀,hw,hj,_⟩ := h T hT (ht.trans h₀')
  let P := fun u => G (W u)
  have hP : P 0 = 0 := by simp only [P,hw₀,map_zero]
  have hd (u v : J → (ℝ × E) →ᵇ F) :
      ‖P u - P v‖ ≤ K*C*Real.sqrt T*‖u-v‖ := by
    refine (hk _ _).trans ((mul_le_mul_of_nonneg_left (hw u v) hK).trans ?_)
    exact le_of_eq (by ring)
  have he (u : J → (ℝ × E) →ᵇ F) (i : J) (t : ℝ) (x : E) :
      N i x (P u i (t,x)) = N i x
        (∑ j, B i j x (frozenJet e (A j) (b j) T (u j) (t,φ i j x))) := by
    by_cases hx : x ∈ ball (center i) (2*r i)
    · simp only [P,hG,(hη i).2.1 x hx,one_smul,hj]
    · rw [hN₀ i x hx,hN₀ i x hx]
  obtain ⟨v,hv,hstep,hb',ht'⟩ := hs T hT ht N hN hm hl' P hP hd U hU
    (fun i p => (heq i p.1 p.2).trans (he U i p.1 p.2).symm)
  exact ⟨v,hv,fun k i t x => (hstep k i (t,x)).trans (he (v k) i t x),hb',ht'⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
