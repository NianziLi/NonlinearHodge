import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSmoothCorrection
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatBoundedComposition
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoefficientTranslation

open scoped BoundedContinuousFunction
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F V Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]


/-- Spatial translation, acting isometrically without any uniform
continuity assumption on the field. -/
def shiftField (a : E) (u : (ℝ × E) →ᵇ F) : (ℝ × E) →ᵇ F :=
  u.compContinuous ⟨fun p => (p.1,p.2+a),
    continuous_fst.prodMk (continuous_snd.add continuous_const)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem shiftField_apply (a : E) (u : (ℝ × E) →ᵇ F) (p : ℝ × E) :
    shiftField a u p = u (p.1,p.2+a) := rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem shiftField_neg (a : E) (u : (ℝ × E) →ᵇ F) :
    shiftField (-a) (shiftField a u) = u := by
  ext p
  simp [shiftField_apply]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem norm_shiftField (a : E) (u : (ℝ × E) →ᵇ F) :
    ‖shiftField a u‖ = ‖u‖ := by
  have h (b : E) (v : (ℝ × E) →ᵇ F) : ‖shiftField b v‖ ≤ ‖v‖ :=
    v.norm_compContinuous_le _
  refine le_antisymm (h _ _) ?_
  simpa only [shiftField_neg] using h (-a) (shiftField a u)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ Z]

/-- A translated smooth finite-dimensional coefficient and a smooth
reaction on the first jet give smooth superposition operators on bounded
continuous fields. Their local Lipschitz bounds are uniform in the shift. -/
theorem translatedReaction (c : E → V) (hc : ContDiff ℝ ∞ c)
    (he : ∃ d : V, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → c x = d)
    (N : V × F × Z → F) (hN : ContDiff ℝ ∞ N) {r : ℝ} (hr : 0 < r) :
    ∃ (M K : ℝ) (Q : E → ((ℝ × E) →ᵇ F) → ((ℝ × E) →ᵇ Z) → ((ℝ × E) →ᵇ F)),
      0 ≤ K ∧ ContDiff ℝ ∞
        (fun q : E × ((ℝ × E) →ᵇ F) × ((ℝ × E) →ᵇ Z) => Q q.1 q.2.1 q.2.2) ∧
      (∀ a u v p, Q a u v p = N (c (p.2+a),u p,v p)) ∧
      (∀ a, ‖Q a 0 0‖ ≤ M) ∧
      ∀ a y y' z z', ‖y‖ ≤ r → ‖y'‖ ≤ r → ‖z‖ ≤ r → ‖z'‖ ≤ r →
        ‖Q a y z - Q a y' z'‖ ≤ K * (‖y-y'‖ + ‖z-z'‖) := by
  obtain ⟨U,hU,hc'⟩ := smoothTranslation c hc he (x := fun p : ℝ × E => p.2) continuous_snd
  let Q (a : E) (u : (ℝ × E) →ᵇ F) (v : (ℝ × E) →ᵇ Z) :=
    fieldComposition N hN.continuous (fieldPair (U a,fieldPair (u,v)))
  have hQ (a : E) (u : (ℝ × E) →ᵇ F) (v : (ℝ × E) →ᵇ Z) (p : ℝ × E) :
      Q a u v p = N (c (p.2+a),u p,v p) := by
    simp only [Q,fieldComposition_apply,fieldPair_apply,hc']
  let B := max ‖U 0‖ r
  have hmem (a : E) (y : (ℝ × E) →ᵇ F) (z : (ℝ × E) →ᵇ Z)
      (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r) (p : ℝ × E) :
      (c (p.2+a),y p,z p) ∈ closedBall (0 : V × F × Z) B := by
    have h := (U 0).norm_coe_le_norm (p.1,p.2+a)
    simp only [hc',add_zero] at h
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    refine max_le (h.trans (le_max_left _ _)) ?_
    rw [Prod.norm_def]
    exact (max_le ((y.norm_coe_le_norm p).trans hy)
      ((z.norm_coe_le_norm p).trans hz)).trans (le_max_right _ _)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : V × F × Z) B).exists_bound_of_continuousOn
    hN.continuous.continuousOn
  obtain ⟨K,hK⟩ := hN.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : V × F × Z) B) (isCompact_closedBall _ _)
  refine ⟨M,K,Q,K.coe_nonneg,?_,hQ,?_,?_⟩
  · let B₁ := fieldPair (X := ℝ × E) (E := F) (F := Z)
    let B₂ := fieldPair (X := ℝ × E) (E := V) (F := F × Z)
    have hp : ContDiff ℝ ∞ (fun q : E × ((ℝ × E) →ᵇ F) × ((ℝ × E) →ᵇ Z) =>
        B₂ (U q.1,B₁ q.2)) :=
      B₂.contDiff.comp ((hU.comp contDiff_fst).prodMk (B₁.contDiff.comp contDiff_snd))
    exact (fieldComposition_smooth N hN).comp hp
  · intro a
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro p
    rw [hQ]
    exact hM _ (hmem a 0 0 (by simpa using hr.le) (by simpa using hr.le) p)
  · intro a y y' z z' hy hy' hz hz'
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro p
    change ‖Q a y z p - Q a y' z' p‖ ≤ _
    rw [hQ,hQ]
    have h := hK.dist_le_mul _ (hmem a y z hy hz p) _ (hmem a y' z' hy' hz' p)
    rw [dist_eq_norm,dist_eq_norm] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    change ‖(c (p.2+a)-c (p.2+a),y p-y' p,z p-z' p)‖ ≤ _
    simp only [sub_self,Prod.norm_def,norm_zero]
    refine max_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    exact max_le (le_trans ((y-y').norm_coe_le_norm p) (le_add_of_nonneg_right (norm_nonneg _)))
      (le_trans ((z-z').norm_coe_le_norm p) (le_add_of_nonneg_left (norm_nonneg _)))


omit [FiniteDimensional ℝ F] in
private theorem shift_unique_smooth [CompleteSpace F] (G : E → ((ℝ × E) →ᵇ F) → ((ℝ × E) →ᵇ F))
    (hg : ContDiff ℝ ∞ (Function.uncurry G))
    (he : ∀ a u, G a (shiftField a u) = shiftField a (G 0 u))
    {r : ℝ} (hk : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖G 0 x - G 0 y‖ ≤ ‖x-y‖/2)
    (u : (ℝ × E) →ᵇ F) (hu : ‖u‖ < r) (hu' : u = G 0 u) :
    ContDiff ℝ ∞ (fun a => shiftField a u) := by
  have hsub (a : E) (x y : (ℝ × E) →ᵇ F) :
      ‖shiftField a x - shiftField a y‖ = ‖x-y‖ := norm_shiftField a (x-y)
  rw [contDiff_iff_contDiffAt]
  intro a
  refine (smoothCorrection G (fun b => shiftField b u) (a := a)
    (by simpa only [norm_shiftField] using hu) hg.contDiffAt ?_).1
  refine Eventually.of_forall fun b => ⟨⟨by rw [norm_shiftField]; exact hu.le,?_⟩,?_⟩
  · exact (he b u).trans (congrArg (shiftField b) hu'.symm) |>.symm
  · have hsurj : Function.Surjective (shiftField (F := F) b) := by
      intro x
      exact ⟨shiftField (-b) x,by simpa only [neg_neg] using shiftField_neg (-b) x⟩
    intro x y
    obtain ⟨x,rfl⟩ := hsurj x
    obtain ⟨y,rfl⟩ := hsurj y
    rw [norm_shiftField,norm_shiftField,he,he,hsub,hsub]
    exact hk x y

omit [FiniteDimensional ℝ Z] in
/-- Translated nonlinear first-jet operators possess a smooth family of
solutions in the uniform norm, and this family consists precisely of the
translates of the unshifted source. -/
theorem smoothJetCorrection
    (P : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F))
    (D : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ Z))
    (R : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F))
    (Q : E → ((ℝ × E) →ᵇ F) → ((ℝ × E) →ᵇ Z) → ((ℝ × E) →ᵇ F))
    (hP : ContDiff ℝ ∞ P) (hD : ContDiff ℝ ∞ D) (hR : ContDiff ℝ ∞ R)
    (hQ : ContDiff ℝ ∞ (fun q : E × ((ℝ × E) →ᵇ F) × ((ℝ × E) →ᵇ Z) => Q q.1 q.2.1 q.2.2))
    (ep : ∀ a u, P a (shiftField a u) = shiftField a (P 0 u))
    (ed : ∀ a u, D a (shiftField a u) = shiftField a (D 0 u))
    (er : ∀ a u, R a (shiftField a u) = shiftField a (R 0 u))
    (eq : ∀ a u v, Q a (shiftField a u) (shiftField a v) = shiftField a (Q 0 u v))
    {p d k M L r : ℝ} (hL : 0 ≤ L) (hM : ‖Q 0 0 0‖ ≤ M)
    (hp : ‖P 0‖ ≤ p) (hd : ∀ u, ‖D 0 u‖ ≤ d*‖u‖) (hd' : 0 ≤ d) (hk : ‖R 0‖ ≤ k)
    (h₁ : p*(2*M+1) ≤ r) (h₂ : d*(2*M+1) ≤ r) (h₃ : L*(p+d)+k ≤ 1/2)
    (hn : ∀ y y' z z', ‖y‖ ≤ r → ‖y'‖ ≤ r → ‖z‖ ≤ r → ‖z'‖ ≤ r →
        ‖Q 0 y z - Q 0 y' z'‖ ≤ L * (‖y-y'‖ + ‖z-z'‖)) :
    ∃ u : (ℝ × E) →ᵇ F, ‖u‖ < 2*M+1 ∧ u = Q 0 (P 0 u) (D 0 u) - R 0 u ∧
      (∀ v, ‖v‖ ≤ 2*M+1 → v = Q 0 (P 0 v) (D 0 v) - R 0 v → v = u) ∧
      ContDiff ℝ ∞ (fun a => shiftField a u) ∧
      ContDiff ℝ ∞ (fun a => shiftField a (P 0 u)) ∧
      ContDiff ℝ ∞ (fun a => shiftField a (D 0 u)) := by
  let G := fun a u => Q a (P a u) (D a u) - R a u
  have hG : ContDiff ℝ ∞ (Function.uncurry G) := by
    have hp' : ContDiff ℝ ∞ (fun q : E × ((ℝ × E) →ᵇ F) => P q.1 q.2) :=
      (hP.comp contDiff_fst).clm_apply contDiff_snd
    have hd'' : ContDiff ℝ ∞ (fun q : E × ((ℝ × E) →ᵇ F) => D q.1 q.2) :=
      (hD.comp contDiff_fst).clm_apply contDiff_snd
    have hr' : ContDiff ℝ ∞ (fun q : E × ((ℝ × E) →ᵇ F) => R q.1 q.2) :=
      (hR.comp contDiff_fst).clm_apply contDiff_snd
    exact (hQ.comp (contDiff_fst.prodMk (hp'.prodMk hd''))).sub hr'
  have hshift (a : E) (u : (ℝ × E) →ᵇ F) : G a (shiftField a u) = shiftField a (G 0 u) := by
    unfold G
    rw [ep,ed,er,eq]
    rfl
  have hlip := correction_lipschitz (P 0) (D 0) (R 0) (Q 0) hL hp
    ((D 0).opNorm_le_bound hd' hd) hk h₁ h₂ h₃ hn
  have hm : ‖G 0 0‖ ≤ M := by simpa only [G,map_zero,sub_zero] using hM
  obtain ⟨u,hu,hfix,hunique⟩ := correction_fixedPoint (G 0) hm hlip
  have hsm := shift_unique_smooth G hG hshift hlip u hu hfix
  refine ⟨u,hu,hfix,hunique,hsm,?_,?_⟩
  · simp_rw [← ep]
    exact hP.clm_apply hsm
  · simp_rw [← ed]
    exact hD.clm_apply hsm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
