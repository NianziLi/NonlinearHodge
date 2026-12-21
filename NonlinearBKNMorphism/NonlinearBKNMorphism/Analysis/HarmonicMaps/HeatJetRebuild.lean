import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetData
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetCutoff
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F Z J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype J]


omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem block_continuous (B : E → Z →L[ℝ] Z) (φ : E → E)
    (hc : Continuous B) (hφ : ∀ x, B x ≠ 0 → ContinuousAt φ x)
    (v : (ℝ × E) →ᵇ Z) :
    Continuous (fun p : ℝ × E => B p.2 (v (p.1,φ p.2))) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hz : B p.2 = 0
  · rw [ContinuousAt,hz,zero_apply]
    apply squeeze_zero_norm (a := fun q : ℝ × E => ‖B q.2‖ * ‖v‖)
    · intro q
      exact ((B q.2).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _))
    have h : Continuous (fun q : ℝ × E => ‖B q.2‖ * ‖v‖) :=
      (hc.comp continuous_snd).norm.mul continuous_const
    simpa only [hz,norm_zero,zero_mul] using h.tendsto p
  · have h' : ContinuousAt (fun q : ℝ × E => (q.1,φ q.2)) p :=
      continuousAt_fst.prodMk ((hφ p.2 hz).comp continuousAt_snd)
    exact (hc.comp continuous_snd).continuousAt.clm_apply (v.continuous.continuousAt.comp h')

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Finite reconstruction from bounded fields on charts. A transition
need only be continuous where its coefficient is nonzero. -/
theorem boundedFieldRebuild
    (B : J → J → E → Z →L[ℝ] Z) (φ : J → J → E → E)
    (hc : ∀ i j, Continuous (B i j)) (hs : ∀ i j, HasCompactSupport (B i j))
    (hφ : ∀ i j x, B i j x ≠ 0 → ContinuousAt (φ i j) x) :
    ∃ G : (J → (ℝ × E) →ᵇ Z) →L[ℝ] (J → (ℝ × E) →ᵇ Z),
      ∀ u i p, G u i p = ∑ j, B i j p.2 (u j (p.1,φ i j p.2)) := by
  have hbound (i j : J) := (hs i j).exists_bound_of_continuous (hc i j)
  choose c hc' using hbound
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i : J => ∑ j, c i j)
  let H (u : J → (ℝ × E) →ᵇ Z) (i : J) (p : ℝ × E) :=
    ∑ j, B i j p.2 (u j (p.1,φ i j p.2))
  have hcont (u : J → (ℝ × E) →ᵇ Z) (i : J) : Continuous (H u i) := by
    exact continuous_finsetSum _ (fun j _ => block_continuous _ _ (hc i j) (hφ i j) (u j))
  have hnorm (u : J → (ℝ × E) →ᵇ Z) (i : J) (p : ℝ × E) :
      ‖H u i p‖ ≤ max 0 C * ‖u‖ := by
    have h₁ : (∑ j, c i j) ≤ max 0 C := (hC ⟨i,rfl⟩).trans (le_max_right _ _)
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (norm_nonneg u)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    refine ((B i j p.2).le_opNorm _).trans (mul_le_mul (hc' i j p.2)
      (((u j).norm_coe_le_norm _).trans (norm_le_pi_norm u j)) (norm_nonneg _) ?_)
    exact (norm_nonneg _).trans (hc' i j p.2)
  let L : (J → (ℝ × E) →ᵇ Z) →ₗ[ℝ] (J → (ℝ × E) →ᵇ Z) :=
    { toFun := fun u i =>
        BoundedContinuousFunction.ofNormedAddCommGroup (H u i) (hcont u i) _ (hnorm u i)
      map_add' := by
        intro u v
        funext i
        apply BoundedContinuousFunction.ext
        intro p
        change H (u+v) i p = H u i p + H v i p
        simp only [H,Pi.add_apply,add_apply,map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r u
        funext i
        apply BoundedContinuousFunction.ext
        intro p
        change H (r • u) i p = r • H u i p
        simp only [H,Pi.smul_apply,smul_apply,map_smul,Finset.smul_sum] }
  have hL (u : J → (ℝ × E) →ᵇ Z) : ‖L u‖ ≤ max 0 C * ‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_left _ _) (norm_nonneg u))).mpr
    intro i
    exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (hnorm u i)
  exact ⟨L.mkContinuous (max 0 C) hL,fun _ _ _ => rfl⟩

/-- Smooth localization of the coupled jet blocks with no assumptions
on how the transitions have been extended beyond the overlaps. -/
theorem heatJetRebuild (c : J → E) (r : J → ℝ) (hr : ∀ i, 0 < r i)
    (B : J → J → E → HeatJet E F →L[ℝ] HeatJet E F) (φ : J → J → E → E)
    (hc : ∀ i j, ContDiffOn ℝ ∞ (B i j) (ball (c i) (3*r i)))
    (hφ : ∀ i j x, x ∈ ball (c i) (3*r i) → B i j x ≠ 0 → ContinuousAt (φ i j) x) :
    ∃ (η : J → E → ℝ)
      (G : (J → (ℝ × E) →ᵇ HeatJet E F) →L[ℝ] (J → (ℝ × E) →ᵇ HeatJet E F)),
      (∀ i, ContDiff ℝ ∞ (η i) ∧ (∀ x ∈ ball (c i) (2*r i), η i x = 1) ∧
        tsupport (η i) ⊆ ball (c i) (3*r i) ∧ ∀ x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => η i x • B i j x) ∧
        HasCompactSupport (fun x => η i x • B i j x)) ∧
      ∀ u i p, G u i p = η i p.2 • ∑ j, B i j p.2 (u j (p.1,φ i j p.2)) := by
  choose η hη using fun i => existsJetCutoff (c i) (hr i)
  let W := fun i j x => η i x • B i j x
  have hw (i j : J) := jetCutoff_smooth (c i) (hr i) (hη i).1 (hη i).2.2.1 (hc i j)
  have hs (i j : J) (x : E) (hx : W i j x ≠ 0) : ContinuousAt (φ i j) x := by
    have he : η i x ≠ 0 := fun h => hx (by apply ContinuousLinearMap.ext; intro u; simp [W,h,smul_apply])
    exact hφ i j x ((hη i).2.2.1 (subset_closure he)) (fun h => hx (by apply ContinuousLinearMap.ext; intro u; simp [W,h,smul_apply]))
  obtain ⟨G,hG⟩ := boundedFieldRebuild W φ (fun i j => (hw i j).1.continuous)
    (fun i j => (hw i j).2) hs
  refine ⟨η,G,hη,hw,?_⟩
  intro u i p
  rw [hG,Finset.smul_sum]
  rfl

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
