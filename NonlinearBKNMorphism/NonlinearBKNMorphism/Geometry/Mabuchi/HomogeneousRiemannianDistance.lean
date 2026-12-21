import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantRiemannianDistance
import NonlinearBKNMorphism.Geometry.Mabuchi.StableMinimizingSegments
import Mathlib.Geometry.Manifold.Riemannian.Basic

noncomputable section
open Filter MeasureTheory Set Bundle Manifold Bornology
open scoped ContDiff Topology Manifold ENNReal
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization (RiemannianMetrics)
open NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete

namespace ComplexFiberBundle.Geometry.Mabuchi.Homogeneous

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "T" => TangentSpace I

private lemma ellipsoid_bounded (q : E →L[ℝ] E →L[ℝ] ℝ)
    (hp : ∀ v, v ≠ 0 → 0 < q v v) : IsVonNBounded ℝ {v : E | q v v < 1} := by
  have hc : Continuous (fun x => q x x) := q.continuous.clm_apply continuous_id
  obtain ⟨a,ha,hl⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    hc.continuousOn (a := 0) (fun x hx => hp x (by
      rintro rfl
      simp at hx))
  rw [NormedSpace.isVonNBounded_iff ℝ,isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt a⁻¹,fun x hx => ?_⟩
  by_cases h : x = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  have hq := hl _ hs
  simp only [map_smul,smul_apply,smul_eq_mul,inv_mul_eq_div] at hq
  rw [Real.le_sqrt (norm_nonneg _) (inv_pos.mpr ha).le,← one_div,le_div_iff₀ ha,mul_comm]
  rw [sq,← mul_assoc]
  exact ((le_div_iff₀ hn).mp ((le_div_iff₀ hn).mp hq)).trans (le_of_lt hx)

omit [FiniteDimensional ℝ E] in
private lemma chartD_eq_symm (a x : M) (hx : x ∈ (chartAt E a).source) (v : E) :
    (trivializationAt E (TangentSpace I) a).symm x v = chartD a (chartAt E a x) v := by
  have hm : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := hx
  rw [← Trivialization.symmL_apply (R := ℝ) _ hm,
    TangentBundle.symmL_trivializationAt_eq_core hx,tangentBundleCore_coordChange_achart]
  unfold chartD
  rw [(chartAt E a).left_inv hx]
  have hr : range I = univ := eq_univ_of_forall fun t => ⟨t,rfl⟩
  rw [hr,fderivWithin_univ]
  rfl

/-- The smooth coefficients in the preferred charts define a continuous
inner product on the tangent bundle in its original topology. -/
def continuousMetric (h : RiemannianMetrics E M) :
    Bundle.ContinuousRiemannianMetric E (fun x : M => TangentSpace I x) where
  inner x := h.val x
  symm := h.property.1
  pos := h.property.2.1
  isVonNBounded x := ellipsoid_bounded (h.val x) (h.property.2.1 x)
  continuous := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [continuousAt_hom_bundle]
    refine ⟨continuousAt_id,?_⟩
    have hc := (h.property.2.2 a _ ((chartAt E a).map_source
      (mem_chart_source E a))).continuousAt.comp ((chartAt E a).continuousAt
        (mem_chart_source E a))
    apply hc.congr_of_eventuallyEq
    filter_upwards [chart_source_mem_nhds E a] with x hx
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have hm : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := hx
    have hu : x ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) a).baseSet := mem_univ _
    dsimp only [TotalSpace.mk',Function.comp_apply]
    refine (inCoordinates_apply_eq₂ (𝕜 := ℝ) (ϕ := h.val x) (v := v) (w := w) hm hm hu).trans ?_
    rw [chartD_eq_symm a x hx,chartD_eq_symm a x hx]
    unfold twoChart
    rw [(chartAt E a).left_inv hx]
    have ht : (trivializationAt ℝ (Trivial M ℝ) a).linearMapAt ℝ x = LinearMap.id :=
      Trivial.linearMapAt_trivialization ℝ M ℝ x
    rw [ht]
    rfl

variable [T3Space M] [ConnectedSpace M]

private lemma finite_edist {X : Type*} [EMetricSpace X] [ConnectedSpace X] (x y : X) :
    edist x y ≠ ⊤ := by
  have h : Metric.eball y ⊤ = univ :=
    Metric.isClopen_eball_top.eq_univ ⟨y,Metric.mem_eball_self ENNReal.zero_lt_top⟩
  exact (show edist x y < ⊤ from Metric.mem_eball.mp
    (show x ∈ Metric.eball y ⊤ by rw [h]; exact mem_univ _)).ne

/-- The length distance on this connected manifold is finite.
The induced topology is definitionally the input topology. -/
abbrev metricOf (h : RiemannianMetrics E M) : MetricSpace M :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨(continuousMetric h).toRiemannianMetric⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  EMetricSpace.toMetricSpace finite_edist

/-- No replacement of the input manifold topology is necessary. -/
theorem metricOf_topology (h : RiemannianMetrics E M) :
    (metricOf h).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) := rfl

theorem metricOf_edist (h : RiemannianMetrics E M) :
    letI := metricOf h
    letI := metricENorm h.val
    ∀ x y : M, edist x y = riemannianEDist I x y := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨(continuousMetric h).toRiemannianMetric⟩
  have he : (fun x : M => (inferInstance : ENorm (TangentSpace I x))) = metricENorm h.val := by
    funext x
    apply congrArg ENorm.mk
    funext v
    change ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (inner ℝ v v))
    rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact (ofReal_norm _).symm
  rw [← he]
  intro x y
  rfl

theorem metricOf_dist (h : RiemannianMetrics E M) :
    letI := metricOf h
    ∀ x y : M, dist x y = distance h.val x y := by
  let := metricOf h
  intro x y
  rw [← ENNReal.toReal_ofReal (dist_nonneg (x := x) (y := y)),← edist_dist,metricOf_edist h]
  rfl

theorem metricOf_smul {G : Type*} [Group G] [MulAction G M]
    (h : RiemannianMetrics E M)
    (hs : ∀ a : G, ContMDiff I I ∞ (fun z : M => a • z))
    (hinv : ∀ (a : G) (q : M) (v w : E),
      h.val (a • q) (chartDifferential E E (fun z : M => a • z) q v)
        (chartDifferential E E (fun z : M => a • z) q w) = h.val q v w) :
    letI := metricOf h
    ∀ (a : G) (x y : M), dist (a • x) (a • y) = dist x y := by
  intro a x y
  rw [metricOf_dist,metricOf_dist]
  exact distance_smul_eq hs hinv a x y

/-- Transitive isometries transport one compact ball to compact balls
of the same positive radius around all points. -/
theorem uniform_compact_ball {X G : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [Nonempty X] [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    (hinv : ∀ (a : G) (x y : X), dist (a • x) (a • y) = dist x y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, IsCompact (Metric.closedBall x r) := by
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨r,hr,hK⟩ := Metric.exists_isCompact_closedBall o
  refine ⟨r,hr,fun x => ?_⟩
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G o x
  have h : Isometry (fun y : X => g • y) := Isometry.of_dist_eq (hinv g)
  have he : (fun y => g • y) '' (Metric.closedBall o r) = Metric.closedBall (g • o) r := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact Metric.mem_closedBall.mpr ((hinv g z o).trans_le (Metric.mem_closedBall.mp hz))
    · intro hy
      refine ⟨g⁻¹ • y,Metric.mem_closedBall.mpr ?_,smul_inv_smul _ _⟩
      rw [← hinv g,smul_inv_smul]
      exact Metric.mem_closedBall.mp hy
  rw [← he]
  exact hK.image h.continuous

end ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
end
