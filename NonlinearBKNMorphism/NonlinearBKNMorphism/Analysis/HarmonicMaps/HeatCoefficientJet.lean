import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPullbackLaplacian
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetData

/-!
# Action of varying coefficients on the spatial data of a heat equation

The three entries are the value, the spatial derivative, and the
parabolic residual. The residual includes the metric Laplacian of the
coefficient and the mixed term in the product rule.
-/
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open CompactRealFormMetricDescent Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness of the metric Laplacian along a varying frame. -/
theorem metricLaplacian_smooth {g : E → Bil E}
    {c : E → Fin (Module.finrank ℝ E) → E} {T : E → F} {x : E}
    (hΓ : ContDiffAt ℝ ∞ (metricChristoffel g) x)
    (hc : ∀ i, ContDiffAt ℝ ∞ (fun z => c z i) x)
    (hT : ContDiffAt ℝ ∞ T x) :
    ContDiffAt ℝ ∞ (fun z => metricLaplacian g T z (c z)) x := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ T) x := hT.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ T)) x := h₁.fderiv_right (by simp)
  unfold metricLaplacian
  refine (ContDiffAt.sum ?_).add (h₁.clm_apply (ContDiffAt.sum ?_).neg)
  · exact fun i _ => (h₂.clm_apply (hc i)).clm_apply (hc i)
  · exact fun i _ => (hΓ.clm_apply (hc i)).clm_apply (hc i)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Linear action of a coefficient change after spatial pullback. -/
def coefficientJet (g : E → Bil E) (c : E → Fin (Module.finrank ℝ E) → E)
    (T : E → F →L[ℝ] F) (φ : E → E) (x : E) : HeatJet E F →L[ℝ] HeatJet E F :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u =>
        (T x u.1, (T x).comp (u.2.1.comp (fderiv ℝ φ x)) + (fderiv ℝ T x).flip u.1,
          T x u.2.2 - metricLaplacian g T x (c x) u.1 -
            (2 : ℝ) • ∑ i, fderiv ℝ T x (c x i) (u.2.1 (fderiv ℝ φ x (c x i))))
      map_add' := by
        rintro ⟨a,A,r⟩ ⟨b,B,s⟩
        refine Prod.ext (map_add _ _ _) (Prod.ext ?_ ?_)
        · apply ContinuousLinearMap.ext
          intro v
          simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.comp_apply,
            add_apply, ContinuousLinearMap.flip_apply, map_add]
          abel
        · simp only [Prod.fst_add, Prod.snd_add, add_apply, map_add,
            Finset.sum_add_distrib, smul_add]
          abel
      map_smul' := by
        rintro t ⟨a,A,r⟩
        refine Prod.ext (map_smul _ _ _) (Prod.ext ?_ ?_)
        · apply ContinuousLinearMap.ext
          intro v
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, add_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_apply,
            map_smul, smul_add]
        · simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_apply,
            map_smul, smul_sub, ← Finset.smul_sum, smul_comm (2 : ℝ) t] }

/-- Explicit value, differential and residual components. -/
theorem coefficientJet_apply (g : E → Bil E) (c : E → Fin (Module.finrank ℝ E) → E)
    (T : E → F →L[ℝ] F) (φ : E → E) (x : E) (a : F) (A : E →L[ℝ] F) (r : F) :
    coefficientJet g c T φ x (a,A,r) =
      (T x a, (T x).comp (A.comp (fderiv ℝ φ x)) + (fderiv ℝ T x).flip a,
        T x r - metricLaplacian g T x (c x) a -
          (2 : ℝ) • ∑ i, fderiv ℝ T x (c x i) (A (fderiv ℝ φ x (c x i)))) := rfl

/-- The coefficient action is smooth as an operator on jets. -/
theorem coefficientJet_smooth {g : E → Bil E} {c : E → Fin (Module.finrank ℝ E) → E}
    {T : E → F →L[ℝ] F} {φ : E → E} {x : E}
    (hΓ : ContDiffAt ℝ ∞ (metricChristoffel g) x)
    (hc : ∀ i, ContDiffAt ℝ ∞ (fun z => c z i) x)
    (hT : ContDiffAt ℝ ∞ T x) (hφ : ContDiffAt ℝ ∞ φ x) :
    ContDiffAt ℝ ∞ (coefficientJet g c T φ) x := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ T) x := hT.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ φ) x := hφ.fderiv_right (by simp)
  have h₃ := metricLaplacian_smooth hΓ hc hT
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  rintro ⟨a,A,r⟩
  rw [contDiffWithinAt_univ]
  simp only [coefficientJet_apply]
  have hA : ContDiffAt ℝ ∞ (fun _ : E => A) x := contDiffAt_const
  refine (hT.clm_apply contDiffAt_const).prodMk (ContDiffAt.prodMk ?_ ?_)
  · rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro v
    rw [contDiffWithinAt_univ]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    exact (hT.clm_apply (hA.clm_apply (h₂.clm_apply contDiffAt_const))).add
      ((h₁.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  · refine ((hT.clm_apply contDiffAt_const).sub (h₃.clm_apply contDiffAt_const)).sub
      (ContDiffAt.const_smul _ (ContDiffAt.sum ?_))
    intro i _
    exact (h₁.clm_apply (hc i)).clm_apply (hA.clm_apply (h₂.clm_apply (hc i)))

/-- Outside the support of the coefficient the entire jet action vanishes.
No regularity of the spatial coordinate map is needed here. -/
theorem coefficientJet_zero (g : E → Bil E) (c : E → Fin (Module.finrank ℝ E) → E)
    (φ : E → E) {T : E → F →L[ℝ] F} {x : E} (h0 : T =ᶠ[𝓝 x] 0) :
    coefficientJet g c T φ x = 0 := by
  have ht : T x = 0 := h0.self_of_nhds
  have hd : fderiv ℝ T =ᶠ[𝓝 x] 0 := by
    filter_upwards [h0.fderiv (𝕜 := ℝ)] with y hy
    exact hy.trans (hasFDerivAt_const _ _).fderiv
  have h₁ : fderiv ℝ T x = 0 := hd.self_of_nhds
  have h₂ : fderiv ℝ (fderiv ℝ T) x = 0 := hd.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv
  apply ContinuousLinearMap.ext
  rintro ⟨a,A,r⟩
  simp [coefficientJet_apply, metricLaplacian, ht, h₁, h₂]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
