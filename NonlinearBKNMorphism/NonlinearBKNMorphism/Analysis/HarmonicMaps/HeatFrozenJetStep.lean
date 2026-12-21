import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPicardStep
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenJetDecay
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFiniteVolterraJets

/-! The three components of the frozen heat jet satisfy a common Picard estimate. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

private abbrev ShiftFamily (u : ℝ × E → F) :=
  SmoothBoundedFamily (fun a : E => fun p : ℝ × E => u (p.1,p.2+a))

private lemma shiftFamily_bcf {u : ℝ × E → F} (hu : ShiftFamily u) :
    ∃ U : (ℝ × E) →ᵇ F, u = ⇑U := by
  obtain ⟨U,_,he⟩ := hu
  refine ⟨U 0,funext fun p => ?_⟩
  simpa using (he 0 p).symm

private lemma shiftFamily_slice {u : ℝ × E → F} (hu : ShiftFamily u) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => u (t,x)) := by
  obtain ⟨U,hU,he⟩ := hu
  let A : ((ℝ × E) →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ (t,(0:E))
  have hh : (fun x => u (t,x)) = A ∘ U := by
    funext x
    change u (t,x) = U x (t,0)
    simpa using (he x (t,0)).symm
  rw [hh]
  exact A.contDiff.comp hU

private lemma shiftFamily_sub {u v : ℝ × E → F} (hu : ShiftFamily u) (hv : ShiftFamily v) :
    ShiftFamily (u-v) := by
  obtain ⟨U,hU,hu⟩ := hu
  obtain ⟨V,hV,hv⟩ := hv
  refine ⟨U-V,hU.sub hV,?_⟩
  intro a p
  change U a p - V a p = _
  rw [hu,hv]
  rfl

private lemma shiftFamily_dX_sub {u v : ℝ × E → F} (hu : ShiftFamily u) (hv : ShiftFamily v)
    (n : ℕ) : dX n (u-v) = dX n u - dX n v := by
  funext p
  exact iteratedFDeriv_sub_apply (i:=n) (x:=p.2)
    ((shiftFamily_slice hu p.1).contDiffAt.of_le (by simp))
    ((shiftFamily_slice hv p.1).contDiffAt.of_le (by simp))

private lemma shiftFamily_pair {u : ℝ × E → F} {v : ℝ × E → G}
    (hu : ShiftFamily u) (hv : ShiftFamily v) {n : ℕ} {T a M : ℝ}
    (hu' : ExpBound T a M (dX n u)) (hv' : ExpBound T a M (dX n v)) :
    ExpBound T a M (dX n (fun p => (u p,v p))) := by
  intro p hp
  have e : dX n (fun q => (u q,v q)) p = (dX n u p).prod (dX n v p) :=
    iteratedFDeriv_prodMk (shiftFamily_slice hu p.1).contDiffAt
      (shiftFamily_slice hv p.1).contDiffAt (by simp)
  have h : ‖(dX n u p).prod (dX n v p)‖ ≤ max ‖dX n u p‖ ‖dX n v p‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (norm_nonneg _))
    intro w
    change ‖(dX n u p w,dX n v p w)‖ ≤ _
    rw [Prod.norm_def]
    have hn : 0 ≤ ∏ i, ‖w i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    exact max_le (((dX n u p).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn))
      (((dX n v p).le_opNorm w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn))
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le (hu' p hp) (hv' p hp)

private lemma lower_common_bound {T : ℝ} {u : ℕ → ℝ × E → F}
    (n : ℕ) (h : ∀ j < n, WindowBounded T (fun i => dX j (u i))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i j, j < n → ExpBound T 0 D (dX j (u i)) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
      obtain ⟨C,_,hc⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      obtain ⟨D,hD,hd⟩ := h n (Nat.lt_succ_self n)
      refine ⟨max C D,le_max_of_le_right hD,?_⟩
      intro i j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj
      · exact (hd i).mono_bound (le_max_right _ _)
      · exact (hc i j hj).mono_bound (le_max_left _ _)

private lemma lower_common_cauchy {T : ℝ} {u : ℕ → ℝ × E → F}
    (n : ℕ) (h : ∀ j < n, WindowCauchy T (fun i => dX j (u i))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → ∀ k < n,
      ExpBound T 0 δ (dX k (u i) - dX k (u j)) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _ _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
      obtain ⟨A,hA⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      obtain ⟨B,hB⟩ := h n (Nat.lt_succ_self n) δ hδ
      refine ⟨max A B,?_⟩
      intro i j hi hj k hk
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hk
      · exact hB i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj)
      · exact hA i j ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hj) k hk

/-- Convert a triangular estimate for one linear operator into the two
estimates required for the Picard iteration. -/
private lemma step_of_decay {T a ε C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (W : (ℝ × E → F) → ℝ × E → G)
    (hsW : ∀ {u}, ShiftFamily u → ShiftFamily (W u))
    (hsub : ∀ {u v}, ShiftFamily u → ShiftFamily v → W (u-v) = W u - W v)
    (hdecay : ∀ (v : ℝ × E → F), ShiftFamily v → ∀ {M D : ℝ}, 0 ≤ M → 0 ≤ D →
      ExpBound T a M (dX n v) → (∀ j < n, ExpBound T 0 D (dX j v)) →
      ExpBound T a (ε*M+C*D) (dX n (W v)))
    {u : ℕ → ℝ × E → F} (hs : ∀ i, ShiftFamily (u i))
    (hlow : ∀ j < n, WindowBounded T (fun i => dX j (u i)) ∧
      WindowCauchy T (fun i => dX j (u i))) :
    PicardStep T a ε (fun i => dX n (u i)) (fun i => dX n (W (u i))) := by
  constructor
  · obtain ⟨D,hD,hd⟩ := lower_common_bound (u:=u) n (fun j hj => (hlow j hj).1)
    exact ⟨C*D,mul_nonneg hC hD,fun i M hM hm => hdecay _ (hs i) hM hD hm (hd i)⟩
  · intro _ η hη
    let δ := η/(C+1)
    have hδ : 0 < δ := div_pos hη (by positivity)
    have hd : C*δ ≤ η := by
      calc
        C*δ ≤ (C+1)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
        _ = η := by unfold δ; field_simp
    obtain ⟨N,hN⟩ := lower_common_cauchy (u:=u) n (fun j hj => (hlow j hj).2) δ hδ
    refine ⟨N,?_⟩
    intro i j hi hj M hM hm
    have h := hdecay _ (shiftFamily_sub (hs i) (hs j)) hM hδ.le
      (by rw [shiftFamily_dX_sub (hs i) (hs j)]; exact hm)
      (fun k hk => by rw [shiftFamily_dX_sub (hs i) (hs j)]; exact hN i j hi hj k hk)
    rw [hsub (hs i) (hs j),shiftFamily_dX_sub (hsW (hs i)) (hsW (hs j))] at h
    exact h.mono_bound (add_le_add le_rfl hd)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

private lemma frozenJet_eq (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    {T : ℝ} (hT : 0 < T) {u : ℝ × E → F} (hs : ShiftFamily u) :
    frozenJet e A b T u = fun p =>
      (volterra (frozen A) T u p,
       volterraB (ContinuousLinearMap.smulRightL ℝ E F) (frozenGradient A) T u p,
       volterra (defect e A b) T u p) := by
  obtain ⟨U,rfl⟩ := shiftFamily_bcf hs
  funext p
  have hd := frozen_potential_deriv A hL ha hi hA.continuous hT U.continuous
    (fun q => U.norm_coe_le_norm q) p.1 p.2
  simp only [frozenJet,hd.fderiv,Prod.mk.eta]

/-- Simultaneous smoothness of the potential, its true derivative, and
the defect under translations in the spatial variable. -/
theorem frozenJet_smooth (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hInv : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    (hJ : ContDiff ℝ ∞ (weight A))
    (heA : ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A x = c)
    (hsb : ContDiff ℝ ∞ b) (heb : ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b x = c)
    {T : ℝ} (hT : 0 < T) {u : ℝ × E → F}
    (hs : SmoothBoundedFamily (fun z : E => fun p : ℝ × E => u (p.1,p.2+z))) :
    SmoothBoundedFamily (fun z : E => fun p : ℝ × E =>
      frozenJet e A b T u (p.1,p.2+z)) := by
  obtain ⟨h₁,h₂,h₃⟩ := heatFrozenJetSmooth e A b hL ha hA hInv hJ heA hsb heb hT (u:=u) hs
  rw [frozenJet_eq e A b hL ha hi hA hT (u:=u) hs]
  exact h₁.pair (h₂.pair h₃)

private lemma frozenJet_sub (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b)
    {T : ℝ} (hT : 0 < T) {u v : ℝ × E → F} (hu : ShiftFamily u) (hv : ShiftFamily v) :
    frozenJet e A b T (u-v) = frozenJet e A b T u - frozenJet e A b T v := by
  obtain ⟨U,rfl⟩ := shiftFamily_bcf hu
  obtain ⟨V,rfl⟩ := shiftFamily_bcf hv
  obtain ⟨_,_,ho⟩ := frozenVolterraOperators (F:=F) e A b hL ha hi hl hb hc
  obtain ⟨P,D,R,_,_,_,he⟩ := ho T hT
  have h (u : (ℝ × E) →ᵇ F) (p : ℝ × E) :
      frozenJet e A b T u p = (P u p,D u p,R u p) := by
    have hp (q : ℝ × E) := (he u q).1
    have hd := (he u p).2.1
    simp only [hp] at hd
    simp only [frozenJet,hp,hd.fderiv,(he u p).2.2]
  funext p
  change frozenJet e A b T ⇑(U-V) p = frozenJet e A b T U p - frozenJet e A b T V p
  rw [h,h,h,map_sub,map_sub,map_sub]
  rfl

/-- For any prescribed positive leading constant, all sufficiently strong
exponential weights give the Picard step for the full frozen jet. -/
theorem frozenJet_step (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hInv : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    (hJ : ContDiff ℝ ∞ (weight A))
    (heA : ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A x = c)
    (hsb : ContDiff ℝ ∞ b) (heb : ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b x = c)
    {T : ℝ} (hT : 0 < T) (n : ℕ) {u : ℕ → ℝ × E → F}
    (hs : ∀ i, SmoothBoundedFamily (fun z : E => fun p : ℝ × E => u i (p.1,p.2+z)))
    (hlow : ∀ j < n, WindowBounded T (fun i => dX j (u i)) ∧
      WindowCauchy T (fun i => dX j (u i))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop,
      PicardStep T a ε (fun i => dX n (u i)) (fun i => dX n (frozenJet e A b T (u i))) := by
  obtain ⟨C,hC,hd⟩ := heatFrozenJetDecay (F:=F) e A b hL ha hi hl hb hA hInv hJ heA hsb heb hT n
  intro ε hε
  filter_upwards [hd ε hε] with a h
  refine step_of_decay (n:=n) (u:=u) hC (frozenJet e A b T)
    (fun {w} hw => frozenJet_smooth e A b hL ha hi hA hInv hJ heA hsb heb hT (u:=w) hw)
    (fun hu hv => frozenJet_sub e A b hL ha hi hl hb hsb.continuous hT hu hv)
    ?_ hs hlow
  intro v hv M D hM hD hm hd'
  obtain ⟨h₁,h₂,h₃⟩ := heatFrozenJetSmooth e A b hL ha hA hInv hJ heA hsb heb hT (u:=v) hv
  obtain ⟨h₁',h₂',h₃'⟩ := h v hv hM hD hm hd'
  rw [frozenJet_eq e A b hL ha hi hA hT hv]
  exact shiftFamily_pair h₁ (h₂.pair h₃) h₁' (shiftFamily_pair h₂ h₃ h₂' h₃')

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
