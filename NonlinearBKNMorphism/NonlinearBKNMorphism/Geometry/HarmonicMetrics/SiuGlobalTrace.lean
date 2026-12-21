import NonlinearBKNMorphism.Geometry.HarmonicMetrics.CompactMetricDivergence
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuMetricTrace

/-! The full real double trace of the exterior derivative of a three-form
is four times the covariant trace of its contraction with the Kähler bivector
and the complex structure. -/
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {g : X → Bil E}


section Pointwise
variable {J : E →L[ℝ] E} {G : E → Bil E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {x : E} {c : E → Three E} {ι : Type*} [Fintype ι] {e : ι → E}

/-- Pointwise double trace identity, with the sign chosen for a
nonpositive Siu form. The frame only has to be orthonormal at the point. -/
theorem double_trace (hJ : ∀ u, J (J u) = -u)
    (h : ContDiffAt ℝ ∞ c x)
    (hcy : ∀ᶠ y in 𝓝 x, ∀ u v w, c y u v w = c y v w u)
    (hs : ∀ u v w, c x u v w = -c x u w v)
    (hg : ContDiffAt ℝ ∞ G x)
    (hi : ∀ᶠ y in 𝓝 x, (G y).IsInvertible)
    (hc : MetricCompatibleAt G Γ x)
    (ht : ∀ u v, Γ x u v = Γ x v u)
    (hp : ∀ u v, Γ x u (J v) = J (Γ x u v))
    (hj : ∀ u v, G x (J u) (J v) = G x u v)
    (he : SpatialFrame G x e) :
    let a := fun y => -traceForm J (G y) (c y)
    ∑ i, ∑ j, threeExterior c x (e i) (J (e i)) (e j) (J (e j)) =
      -4 * ∑ i, (fderiv ℝ a x (e i) (e i) - a x (Γ x (e i) (e i))) := by
  intro a
  let b := fun y => traceForm J (G y) (c y)
  have hd (v : E) : ∑ i, traceEntry J c (Γ x) x v (e i) =
      fderiv ℝ b x v v - b x (Γ x v v) :=
    (traceForm_deriv J h hg hi hc he v).symm
  have han (v : E) : fderiv ℝ a x v v - a x (Γ x v v) =
      -(fderiv ℝ b x v v - b x (Γ x v v)) := by
    change fderiv ℝ (fun y => -b y) x v v - (-b x) (Γ x v v) = _
    rw [fderiv_fun_neg]
    simp only [neg_apply]
    ring
  rw [threeExterior_sum hJ h hcy hs ht hp e]
  simp_rw [hd,han]
  rw [same_trace he hi.self_of_nhds hJ hj b (Γ x), Finset.sum_neg_distrib]
  ring

end Pointwise

private lemma g_chart_smooth (hg : IsSmoothRiemannianMetric E g)
    {x : X} {z : E} (hz : z ∈ (chartAt E x).target) :
    ContDiffAt ℝ ∞ (metricInChart g x) z := by
  have h := metricInChart_smooth hg x _ ((chartAt E x).map_target hz)
  rwa [(chartAt E x).right_inv hz] at h

private lemma g_chart_inv (hg : IsSmoothRiemannianMetric E g)
    {x : X} {z : E} (hz : z ∈ (chartAt E x).target) :
    (metricInChart g x z).IsInvertible := by
  have h := metricInChart_isInvertible g hg.2.1 ((chartAt E x).map_target hz)
  rwa [(chartAt E x).right_inv hz] at h

variable {J : E →L[ℝ] E}

lemma global_trace_change (hg : IsSmoothRiemannianMetric E g)
    {x : X} {z : E} (hz : z ∈ (chartAt E x).target)
    (hj : ∀ v, chartD x z (J v) = J (chartD x z v))
    {C D : Three E} (hC : ∀ u v w, C u v w = D (chartD x z u) (chartD x z v) (chartD x z w)) :
    traceForm J (metricInChart g x z) C =
      (traceForm J (g ((chartAt E x).symm z)) D).comp (chartD x z) := by
  let r := (chartAt E x).symm z
  have hr : r ∈ (chartAt E x).source := (chartAt E x).map_target hz
  have hd : chartD x z = tangentCoordChange 𝓘(ℝ,E) x r r := by
    have h := (chartChange_hasFDerivAt hr (mem_chart_source E r)).fderiv
    rw [(chartAt E x).right_inv hz] at h
    exact h
  have hs : Function.Surjective (chartD x z) := by
    rw [hd]
    exact (chartTransition_leftInverse (mem_chart_source E r) hr).surjective
  have hi : (g r).IsInvertible := by
    obtain ⟨e,hf⟩ := spatialFrame_exists (g := fun _ : E => g r) (x := z)
      (hg.1 _) (hg.2.1 _)
    exact hf.metricInvertible (hg.1 _)

  obtain ⟨e,he⟩ := (sourceOfMetric hg x).basis z hz
  refine traceForm_change hs hj hi ?_ (g_chart_inv hg hz) he hC
  intro v w
  rw [metricInChart_eq g x hz]
  rfl

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]

/-- The double trace of an exact four-form of one sign vanishes pointwise
on a compact manifold with parallel complex structure. -/
theorem compact_three_trace (hg : IsSmoothRiemannianMetric E g)
    (hJ : ∀ u, J (J u) = -u)
    (hj : ∀ x : X, ∀ z ∈ (chartAt E x).target, ∀ v, chartD x z (J v) = J (chartD x z v))
    (hk : ∀ x, ∀ z ∈ (chartAt E x).target,
      let G := metricInChart g x
      (∀ v w, G z (J v) (J w) = G z v w) ∧
      (∀ v w, metricChristoffel G z v (J w) = J (metricChristoffel G z v w)))
    (C₀ : X → Three E) (c : X → E → Three E)
    (hc : ∀ x, ∀ z ∈ (chartAt E x).target, ContDiffAt ℝ ∞ (c x) z)
    (he : ∀ x, ∀ z ∈ (chartAt E x).target,
      ∀ u v w, c x z u v w = C₀ ((chartAt E x).symm z) (chartD x z u) (chartD x z v) (chartD x z w))
    (hcy : ∀ x, ∀ z ∈ (chartAt E x).target, ∀ u v w, c x z u v w = c x z v w u)
    (hs : ∀ x, ∀ z ∈ (chartAt E x).target, ∀ u v w, c x z u v w = -c x z u w v)
    (hn : ∀ x, ∀ z ∈ (chartAt E x).target, ∀ e : Fin (Module.finrank ℝ E) → E,
      SpatialFrame (metricInChart g x) z e →
      (∑ i, ∑ j, threeExterior (c x) z (e i) (J (e i)) (e j) (J (e j))) ≤ 0) :
    ∀ x, ∀ z ∈ (chartAt E x).target, ∀ e : Fin (Module.finrank ℝ E) → E,
      SpatialFrame (metricInChart g x) z e →
      (∑ i, ∑ j, threeExterior (c x) z (e i) (J (e i)) (e j) (J (e j))) = 0 := by
  let A := fun x => -traceForm J (g x) (C₀ x)
  let a := fun x z => -traceForm J (metricInChart g x z) (c x z)
  have ha : ∀ x, ∀ z ∈ (chartAt E x).target, ContDiffAt ℝ ∞ (a x) z :=
    fun x z hz => (traceForm_smooth J (hc x z hz) (g_chart_inv hg hz) (g_chart_smooth hg hz)).neg
  have heq : ∀ x, ∀ z ∈ (chartAt E x).target, a x z =
      (A ((chartAt E x).symm z)).comp (chartD x z) := by
    intro x z hz
    unfold a A
    rw [global_trace_change hg hz (hj x z hz) (he x z hz)]
    rfl
  have hT (x : X) (z : E) (hz : z ∈ (chartAt E x).target)
      (e : Fin (Module.finrank ℝ E) → E) (hfr : SpatialFrame (metricInChart g x) z e) :
      (∑ i, ∑ j, threeExterior (c x) z (e i) (J (e i)) (e j) (J (e j))) =
        -4 * ∑ i, (fderiv ℝ (a x) z (e i) (e i) -
          a x z (metricChristoffel (metricInChart g x) z (e i) (e i))) := by
    have hu := (chartAt E x).open_target.mem_nhds hz
    exact double_trace hJ (hc x z hz) (Filter.eventually_of_mem hu (fun y hy => hcy x y hy))
      (hs x z hz) (g_chart_smooth hg hz)
      (Filter.eventually_of_mem hu (fun y hy => g_chart_inv hg hy))
      ((sourceOfMetric hg x).hc z hz) ((sourceOfMetric hg x).ht z hz)
      (hk x z hz).2 (hk x z hz).1 hfr
  intro x z hz e hfr
  rw [hT x z hz e hfr]
  have h0 := form_trace_zero hg A a ha heq (by
    intro p w hw f hf
    have hh := hn p w hw f hf
    rw [hT p w hw f hf] at hh
    linarith) x z hz e hfr
  rw [← h0,mul_zero]

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
