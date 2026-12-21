import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMetricFlow
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolumeCharts
import Mathlib.LinearAlgebra.Trace

noncomputable section
open Filter Set
open scoped ContDiff Manifold Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open Hadamard CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : E → Bil E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {h : F → Bil F} {Λ : F → F →L[ℝ] F →L[ℝ] F}
  {u : E × ℝ → F} {p : E × ℝ}

/-- Raise the index of the one-form v ↦ h(∂ₜu, dₓu(v)). -/
def heatCurrent (g : E → Bil E) (h : F → Bil F) (u : E × ℝ → F) (p : E × ℝ) : E :=
  (g p.1).inverse ((h (u p) (flowVelocity u p)).comp
    ((fderiv ℝ u p).comp (ContinuousLinearMap.inl ℝ E ℝ)))

private lemma inverse_eval {G : Bil E} (hi : G.IsInvertible) (a : E →L[ℝ] ℝ) :
    G (G.inverse a) = a := by
  obtain ⟨e,rfl⟩ := hi
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply a

lemma heatCurrent_pair (hi : (g p.1).IsInvertible) (h : F → Bil F)
    (u : E × ℝ → F) (v : E) :
    g p.1 (heatCurrent g h u p) v = h (u p) (flowVelocity u p) (spatialDifferential u p v) := by
  rw [heatCurrent, inverse_eval hi]
  rfl

variable [FiniteDimensional ℝ E]

lemma heatCurrent_diff (hg : DifferentiableAt ℝ g p.1) (hi : (g p.1).IsInvertible)
    (hh : DifferentiableAt ℝ h (u p)) (hu : ContDiffAt ℝ 2 u p) :
    DifferentiableAt ℝ (heatCurrent g h u) p := by
  have hr := hu.differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ (flowVelocity u) p :=
    hw.clm_apply (differentiableAt_const _)
  have hgi : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (g p.1) :=
    hi.contDiffAt_map_inverse
  have hd : DifferentiableAt ℝ (fun z : E × ℝ => g z.1) p := hg.comp p differentiableAt_fst
  have hd' : DifferentiableAt ℝ (fun G : Bil E => G.inverse) (g p.1) :=
    hgi.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (fun z : E × ℝ => (g z.1).inverse) p :=
    DifferentiableAt.comp p (g := fun G : Bil E => G.inverse) hd' hd
  exact hG.clm_apply (((hh.comp p hr).clm_apply ht).clm_comp
    (hw.clm_comp (differentiableAt_const _)))

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : Source E ι} {T : Source F κ}

omit [FiniteDimensional ℝ E] in
private lemma metricNear (S : Source E ι) {x : E} (hx : x ∈ S.U) :
    ∀ᶠ y in 𝓝 x, (S.g y).IsInvertible ∧ ∃ c : ι → E, SpatialFrame S.g y c := by
  filter_upwards [S.ho.mem_nhds hx] with y hy
  obtain ⟨c,hc⟩ := S.basis y hy
  exact ⟨hc.metricInvertible (S.hs y hy), c, hc⟩

/-- The diagonal covariant derivative of the current consists of a
mixed Hessian term and a tension term. -/
private lemma heatCurrent_diagonal (hp : p.1 ∈ S.U) (hq : u p ∈ T.U)
    (hu : ContDiffAt ℝ 2 u p) (V : E) :
    S.g p.1 (fderiv ℝ (heatCurrent S.g T.g u) p (V,0) +
      S.Γ p.1 (heatCurrent S.g T.g u p) V) V =
    T.g (u p) (spatialDifferential u p V) (spatialHessSlot S.Γ T.Γ u (0,1) p V) +
    T.g (u p) (flowVelocity u p)
      (covHess (productChristoffel S.Γ) T.Γ u p (V,0) (V,0)) := by
  let J := heatCurrent S.g T.g u
  have hg := (S.hg.contDiffAt (S.ho.mem_nhds hp)).differentiableAt (by simp)
  have hh := (T.hg.contDiffAt (T.ho.mem_nhds hq)).differentiableAt (by simp)
  have hr := hu.differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt (by simp)
  have hi := (metricNear S hp).self_of_nhds.1
  have hJ : DifferentiableAt ℝ J p := heatCurrent_diff hg hi hh hu
  have hpair : (fun q => S.g q.1 (J q) V) =ᶠ[𝓝 p]
      fun q => T.g (u q) (flowVelocity u q) (spatialDifferential u q V) := by
    filter_upwards [(continuousAt_fst (p := p)).eventually (metricNear S hp)] with q hq'
    exact heatCurrent_pair hq'.1 T.g u V
  have ht := flowVelocity_covDeriv S.Γ T.Γ u p hw (V,0)
  have hx := spatialDifferential_covDeriv S.Γ T.Γ u p hw (V,0) V
  have h₁ := (metricPair_fderiv S.g S.Γ Prod.fst J (fun _ => V) p
    differentiableAt_fst hg (S.hc _ hp) hJ (differentiableAt_const _) (V,0)).2
  have h₂ := (metricPair_fderiv T.g T.Γ u (flowVelocity u)
    (fun q => spatialDifferential u q V) p hr hh (T.hc _ hq) ht.1 hx.1 (V,0)).2
  have ht' : covHess (productChristoffel S.Γ) T.Γ u p (V,0) (0,1) =
      spatialHessSlot S.Γ T.Γ u (0,1) p V :=
    covHess_symm _ _ u p hu (productChristoffel_symm S.Γ p (S.ht _ hp))
      (T.ht _ hq) _ _
  rw [hpair.fderiv_eq, h₂, hasFDerivAt_fst.fderiv, fderiv_fun_const, ht.2, ht',
    T.hs _ hq (spatialHessSlot _ _ _ _ _ _), eq_add_of_sub_eq hx.2, map_add] at h₁
  change _ =
    S.g p.1 (fderiv ℝ J p (V,0) + S.Γ p.1 V (J p)) V +
      S.g p.1 (J p) (0 + S.Γ p.1 V V) at h₁
  rw [zero_add, S.ht _ hp V (J p), heatCurrent_pair hi T.g u (S.Γ p.1 V V), ← add_assoc] at h₁
  exact (add_right_cancel h₁).symm

/-- Taking the trace uses the heat equation only at the chosen point. -/
theorem heatCurrent_balance (hp : p.1 ∈ S.U) (hq : u p ∈ T.U)
    (hu : ContDiffAt ℝ 2 u p) (e : ι → E) (he : SpatialFrame S.g p.1 e)
    (heat : fderiv ℝ u p (0,1) = ∑ i, covHess (productChristoffel S.Γ) T.Γ u p
      (e i,0) (e i,0)) :
    fderiv ℝ (spatialEnergy S.g T.g u p.1 e) p (0,1) + 2 * velocitySquare T.g u p =
    2 * ∑ i, S.g p.1 (fderiv ℝ (heatCurrent S.g T.g u) p (e i,0) +
      S.Γ p.1 (heatCurrent S.g T.g u p) (e i)) (e i) := by
  have hg := (S.hg.contDiffAt (S.ho.mem_nhds hp)).differentiableAt (by simp)
  have hh := (T.hg.contDiffAt (T.ho.mem_nhds hq)).differentiableAt (by simp)
  have hr := hu.differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt (by simp)
  have hs := S.hs _ hp
  rw [spatialEnergy_fderiv S.g S.Γ T.Γ T.g u p.1 e he hs p e he hg (metricNear S hp)
    (S.hc _ hp) hs hr hw hh (T.hc _ hq) (T.hs _ hq) (0,1),
    spatialTrace_eq_frame S.g p.1 e _ p e hs he he (he.metricInvertible hs)]
  simp_rw [heatCurrent_diagonal hp hq hu]
  rw [Finset.sum_add_distrib, ← map_sum, ← heat, mul_add]
  rfl

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
