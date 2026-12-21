import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatEnergyCurrent
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolumeDerivative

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

variable [FiniteDimensional ℝ E]

/-- Flux component including the source volume density, in the fixed
basis used to normalize the coordinate Lebesgue measure. -/
def densityFlux (g : E → Bil E) (J : E × ℝ → E)
    (i : Fin (Module.finrank ℝ E)) (p : E × ℝ) : ℝ :=
  chartVolumeDensity (g p.1) * (Module.finBasis ℝ E).coord i (J p)

private lemma trace_frame {ι : Type*} [Fintype ι] {x : E} {e : ι → E}
    (he : SpatialFrame g x e) (B : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E B = ∑ i, g x (B (e i)) (e i) := by
  have h : B = ∑ i, ((g x).flip (e i)).toLinearMap.smulRight (B (e i)) := by
    ext v
    have h₁ := congrArg B (he.expand v)
    simp only [map_sum, map_smul] at h₁
    rw [LinearMap.sum_apply]
    exact h₁.symm
  conv_lhs => rw [h,map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_smulRight _ _

lemma densityFlux_divergence {J : E × ℝ → E} (hJ : DifferentiableAt ℝ J p)
    (hg : DifferentiableAt ℝ g p.1) (hs : ∀ v w, g p.1 v w = g p.1 w v)
    (hp : ∀ v, v ≠ 0 → 0 < g p.1 v v) (hc : MetricCompatibleAt g Γ p.1)
    {ι : Type*} [Fintype ι] {e : ι → E} (he : SpatialFrame g p.1 e) :
    (∑ i, fderiv ℝ (densityFlux g J i) p (Module.finBasis ℝ E i,0)) =
      chartVolumeDensity (g p.1) * ∑ i, g p.1 (fderiv ℝ J p (e i,0) +
        Γ p.1 (J p) (e i)) (e i) := by
  let r := fun x => chartVolumeDensity (g x)
  let b := Module.finBasis ℝ E
  let D := ((fderiv ℝ J p).comp (ContinuousLinearMap.inl ℝ E ℝ)).toLinearMap
  let G := (Γ p.1 (J p)).toLinearMap
  have htr := trace_frame he (D + G)
  rw [map_add] at htr
  change _ = r p.1 * ∑ i, g p.1 ((D + G) (e i)) (e i)
  rw [← htr, mul_add]
  obtain ⟨hr,hΓ⟩ := volumeDensity_derivative hg hs hp hc
  have hr' : HasFDerivAt (fun q : E × ℝ => r q.1)
      ((fderiv ℝ r p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) p :=
    hr.hasFDerivAt.comp p hasFDerivAt_fst
  have h (i) : fderiv ℝ (densityFlux g J i) p (b i,0) =
      r p.1 * b.coord i (D (b i)) + b.coord i (J p) * fderiv ℝ r p.1 (b i) := by
    let d := (b.coord i).toContinuousLinearMap
    have hd := d.hasFDerivAt.comp p hJ.hasFDerivAt
    change fderiv ℝ (fun q : E × ℝ => r q.1 * (d ∘ J) q) p (b i,0) = _
    rw [fderiv_fun_mul hr'.differentiableAt hd.differentiableAt, hr'.fderiv, hd.fderiv]
    rfl
  have hD : LinearMap.trace ℝ E D = ∑ i, b.coord i (D (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  have hG : (∑ i, b.coord i (J p) * fderiv ℝ r p.1 (b i)) =
      r p.1 * LinearMap.trace ℝ E G := by
    have h₁ := congrArg (fderiv ℝ r p.1) (b.sum_repr (J p))
    simp only [map_sum,map_smul,smul_eq_mul] at h₁
    exact h₁.trans (hΓ (J p))
  change (∑ i, fderiv ℝ (densityFlux g J i) p (b i,0)) = _
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hD, hG]

/-- Pointwise first variation in divergence form, with both energies in
the convention of the heat-flow equation. -/
theorem heatEnergy_balance {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Source E ι} {T : Source F κ} (hp : p.1 ∈ S.U) (hq : u p ∈ T.U)
    (hu : ContDiffAt ℝ 2 u p) (e : ι → E) (he : SpatialFrame S.g p.1 e)
    (hpos : ∀ v, v ≠ 0 → 0 < S.g p.1 v v)
    (heat : fderiv ℝ u p (0,1) = ∑ i, covHess (productChristoffel S.Γ) T.Γ u p
      (e i,0) (e i,0)) :
    chartVolumeDensity (S.g p.1) *
      (fderiv ℝ (spatialEnergy S.g T.g u p.1 e) p (0,1) + 2 * velocitySquare T.g u p) =
      2 * ∑ i, fderiv ℝ (densityFlux S.g (heatCurrent S.g T.g u) i) p
        (Module.finBasis ℝ E i,0) := by
  have hg := (S.hg.contDiffAt (S.ho.mem_nhds hp)).differentiableAt (by simp)
  have hh := (T.hg.contDiffAt (T.ho.mem_nhds hq)).differentiableAt (by simp)
  have hs := S.hs _ hp
  have hJ := heatCurrent_diff hg (he.metricInvertible hs) hh hu
  rw [heatCurrent_balance hp hq hu e he heat,
    densityFlux_divergence hJ hg hs hpos (S.hc _ hp) he, mul_left_comm]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
