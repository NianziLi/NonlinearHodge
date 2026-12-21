import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HermitianTraceIdentity
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.CompactMetricDivergence

noncomputable section
open Filter Set Matrix
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Frobenius Manifold
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {H R K P : E → HMat n}

local instance cmpGlobalTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance cmpGlobalModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule

omit [FiniteDimensional ℝ E] in
private theorem trace_germ {F : E → ℝ} {x : E} {Γ : E →L[ℝ] E →L[ℝ] E}
    {e : Fin (Module.finrank ℝ E) → E}
    (h : FlatComparisonAt H R K P x Γ e) (he : F =ᶠ[𝓝 x] relativeTrace R K) :
    (∑ i, (fderiv ℝ (fderiv ℝ F) x (e i) (e i) - fderiv ℝ F x (Γ (e i) (e i)))) =
    ∑ i, let D := reductionForm K P x (e i) - reductionForm H R x (e i)
         (R x * Dᴴ * K x * D).trace.re := by
  have he' : fderiv ℝ F =ᶠ[𝓝 x] fderiv ℝ (relativeTrace R K) :=
    he.eventuallyEq_nhds.mono fun _ hy => hy.fderiv_eq
  rw [he'.fderiv_eq (𝕜:=ℝ),he.fderiv_eq (𝕜:=ℝ)]
  exact relativeTrace_laplacian h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [T2Space X] [CompactSpace X] [SecondCountableTopology X] {g : X → Bil E}

/-- The scalar comparison function is well defined on the base. The
two metric matrices can be represented locally in any common flat frame. -/
def LocalComparisons (g : X → Bil E) (F : X → ℝ) (n : ℕ) : Prop :=
  ∀ x : X, ∀ z ∈ (chartAt E x).target, ∀ e : Fin (Module.finrank ℝ E) → E,
    SpatialFrame (metricInChart g x) z e →
    ∃ H R K P : E → HMat n,
      FlatComparisonAt H R K P z (metricChristoffel (metricInChart g x) z) e ∧
      F ∘ (chartAt E x).symm =ᶠ[𝓝 z] relativeTrace R K


omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] in
theorem LocalComparisons.smooth {F : X → ℝ} (hc : LocalComparisons g F n)
    (hg : IsSmoothRiemannianMetric E g) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F := by
  intro x
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  have hz := c.map_source hx
  obtain ⟨e,he⟩ := spatialFrame_exists (g := metricInChart g x) (x := c x)
    (fun _ _ => hg.1 _ _ _) (chart_positive hg.2.1 x hz)
  obtain ⟨H,R,K,P,h,hf⟩ := hc x (c x) hz e he
  have hd : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (F ∘ c.symm) (c x) :=
    contMDiffAt_iff_contDiffAt.mpr
      ((relativeTrace_smooth h.smoothR h.smoothK).congr_of_eventuallyEq hf)
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
  apply (hd.comp x hs).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  exact congrArg F (c.left_inv hy).symm

/-- On a compact base the logarithmic derivatives of two harmonic
metrics agree in every common flat frame. -/
theorem comparison_global (hg : IsSmoothRiemannianMetric E g)
    {F : X → ℝ} (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F) (hc : LocalComparisons g F n)
    (x : X) (z : E) (hz : z ∈ (chartAt E x).target)
    (e : Fin (Module.finrank ℝ E) → E) (he : SpatialFrame (metricInChart g x) z e)
    (h : FlatComparisonAt H R K P z (metricChristoffel (metricInChart g x) z) e)
    (hf : F ∘ (chartAt E x).symm =ᶠ[𝓝 z] relativeTrace R K) :
    reductionForm H R z = reductionForm K P z := by
  have eq := Siu.scalar_trace_zero hg hF (by
    intro y w hw b hb
    obtain ⟨H',R',K',P',hm,hr⟩ := hc y w hw b hb
    rw [trace_germ hm hr]
    have hR : (R' w).PosDef := by
      rw [← Matrix.inv_eq_right_inv hm.invH.self_of_nhds]
      exact hm.posH.self_of_nhds.inv
    exact Finset.sum_nonneg fun i _ => weightedSquare_nonneg hR hm.posK.self_of_nhds _)
    x z hz e he
  rw [trace_germ h hf] at eq
  have hR : (R z).PosDef := by
    rw [← Matrix.inv_eq_right_inv h.invH.self_of_nhds]
    exact h.posH.self_of_nhds.inv
  have hu (i : Fin (Module.finrank ℝ E)) :
      reductionForm H R z (e i) = reductionForm K P z (e i) := by
    have t := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun j _ => weightedSquare_nonneg hR h.posK.self_of_nhds
        (reductionForm K P z (e j) - reductionForm H R z (e j)))).mp eq.symm i (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((weightedSquare_eq_zero hR h.posK.self_of_nhds _).mp t)).symm
  apply ContinuousLinearMap.ext
  intro v
  rw [← he.expand v,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,hu]

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
