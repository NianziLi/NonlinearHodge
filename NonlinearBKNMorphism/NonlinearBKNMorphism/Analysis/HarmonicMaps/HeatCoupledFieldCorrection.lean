import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetRebuild
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatNonlinearCorrection
import Mathlib.Analysis.Calculus.MeanValue

open scoped BoundedContinuousFunction
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F Z J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype J]


/-- Compact spatial localization and smoothness imply uniform bounds
at zero and a common Lipschitz constant on the unit jet ball. -/
theorem finiteReaction [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    (c : J → E) (r : J → ℝ) (N : J → E → Z → F)
    (hN : ∀ i, ContDiff ℝ ∞ (Function.uncurry (N i)))
    (hz : ∀ i x, x ∉ ball (c i) (2*r i) → ∀ z, N i x z = 0) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ i x, ‖N i x 0‖ ≤ M) ∧
      ∀ i x y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖N i x y - N i x z‖ ≤ L*‖y-z‖ := by
  let S := fun i => closedBall (c i) (2*r i) ×ˢ closedBall (0:Z) 1
  have hco (i : J) : IsCompact (S i) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hv (i : J) : Convex ℝ (S i) :=
    (convex_closedBall _ _).prod (convex_closedBall _ _)
  choose m hm using fun i => (hco i).exists_bound_of_continuousOn (hN i).continuous.continuousOn
  choose l hl using fun i => (hN i).contDiffOn.exists_lipschitzOnWith (by simp) (hv i) (hco i)
  obtain ⟨M,hM⟩ := Finite.bddAbove_range m
  obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun i => (l i : ℝ))
  refine ⟨max 0 M,max 0 L,le_max_left _ _,le_max_left _ _,?_,?_⟩
  · intro i x
    by_cases hx : x ∈ ball (c i) (2*r i)
    · exact (hm i (x,0) ⟨ball_subset_closedBall hx,by simp⟩).trans
        ((hM ⟨i,rfl⟩).trans (le_max_right _ _))
    · rw [hz i x hx,norm_zero]
      exact le_max_left _ _
  · intro i x y z hy hz'
    by_cases hx : x ∈ ball (c i) (2*r i)
    · have h := (hl i).dist_le_mul (x,y)
        ⟨ball_subset_closedBall hx,by simpa [mem_closedBall] using hy⟩
        (x,z) ⟨ball_subset_closedBall hx,by simpa [mem_closedBall] using hz'⟩
      rw [dist_eq_norm,Prod.dist_eq,max_eq_right
        (by rw [dist_self]; exact dist_nonneg),dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_right ((hL ⟨i,rfl⟩).trans
        (le_max_right _ _)) (norm_nonneg _))
    · rw [hz i x hx,hz i x hx,sub_self,norm_zero]
      exact mul_nonneg (le_max_left _ _) (norm_nonneg _)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ Z] in
/-- A system of coupled sections. The jet map need not preserve
components, and is only required to vanish at zero and to have an
O(√T) Lipschitz bound. -/
theorem coupledFieldCorrection [CompleteSpace F]
    {M L C δ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ ∀ T, 0 < T → T ≤ T₀ →
      ∀ N : J → E → Z → F, (∀ i, Continuous (Function.uncurry (N i))) →
      (∀ i x, ‖N i x 0‖ ≤ M) →
      (∀ i x y z, ‖y‖ ≤ δ → ‖z‖ ≤ δ → ‖N i x y - N i x z‖ ≤ L*‖y-z‖) →
      ∀ P : (J → (ℝ × E) →ᵇ F) → (J → (ℝ × E) →ᵇ Z),
      P 0 = 0 → (∀ u v, ‖P u - P v‖ ≤ C*Real.sqrt T*‖u-v‖) →
      ∃ u : J → (ℝ × E) →ᵇ F, ‖u‖ < 2*M+1 ∧
        (∀ i p, u i p = N i p.2 (P u i p)) ∧
        (∀ v : J → (ℝ × E) →ᵇ F, ‖v‖ ≤ 2*M+1 →
          (∀ i p, v i p = N i p.2 (P v i p)) → v = u) ∧
        ‖P u‖ ≤ C*Real.sqrt T*‖u‖ ∧ ‖P u‖ ≤ δ := by
  obtain ⟨t₀,ht₀,h⟩ := correction_window C L M hδ
  refine ⟨min 1 t₀,lt_min zero_lt_one ht₀,min_le_left _ _,?_⟩
  intro T hT ht N hn hm hl P hP hp
  obtain ⟨_,hs,hk⟩ := h T hT (ht.trans (min_le_right _ _))
  have hsmall : L*(C*Real.sqrt T) ≤ 1/2 := by
    have h₁ : 0 ≤ L*(C*T) := by positivity
    have h₂ : 0 ≤ C * Real.sqrt T := by positivity
    linarith
  let R := 2*M+1
  have hr : 0 ≤ R := by unfold R; positivity
  have h₁ (u : J → (ℝ × E) →ᵇ F) : ‖P u‖ ≤ C*Real.sqrt T*‖u‖ := by
    simpa only [hP,sub_zero] using hp u 0
  have h₂ (u : J → (ℝ × E) →ᵇ F) (hu : ‖u‖ ≤ R) : ‖P u‖ ≤ δ :=
    (h₁ u).trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans hs)
  have h₃ (u : J → (ℝ × E) →ᵇ F) (hu : ‖u‖ ≤ R) (i : J) (p : ℝ × E) :
      ‖P u i p‖ ≤ δ :=
    ((P u i).norm_coe_le_norm p).trans ((norm_le_pi_norm _ _).trans (h₂ u hu))
  have hex (u : J → (ℝ × E) →ᵇ F) (i : J) :
      ∃ f : (ℝ × E) →ᵇ F, ‖u‖ ≤ R → ∀ p, f p = N i p.2 (P u i p) := by
    by_cases hu : ‖u‖ ≤ R
    · have hc : Continuous (fun p => N i p.2 (P u i p)) :=
        (hn i).comp (continuous_snd.prodMk (P u i).continuous)
      have hb (p : ℝ × E) : ‖N i p.2 (P u i p)‖ ≤ L*δ + M := by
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
  have hcon (x y : J → (ℝ × E) →ᵇ F) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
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
  obtain ⟨u,hu,hfix,hunique⟩ := correction_fixedPoint G hg hcon
  refine ⟨u,hu,?_,?_,h₁ u,h₂ u hu.le⟩
  · intro i p
    exact (congrArg (fun w : J → (ℝ × E) →ᵇ F => w i p) hfix).trans (hG u i hu.le p)
  · intro v hv hv'
    apply hunique v hv
    funext i
    exact BoundedContinuousFunction.ext fun p => (hv' i p).trans (hG v i hv p).symm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
