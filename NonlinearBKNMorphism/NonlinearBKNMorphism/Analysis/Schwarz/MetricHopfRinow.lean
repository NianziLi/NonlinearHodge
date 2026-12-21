import NonlinearBKNMorphism.Geometry.Mabuchi.HomogeneousMinimizingSegments
import NonlinearBKNMorphism.Geometry.Subfibrations.HermitianCompleteness
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact balls and minimizing segments in the intrinsic metric

The small compact balls need not have a uniform radius. At the supremum
of the radii of compact balls, approximate path splitting gives total
boundedness. Completeness and local compactness then enlarge the radius.
-/

noncomputable section

open Set Filter Metric Manifold
open scoped Topology Manifold ENNReal ContDiff
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete
open NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments

namespace NonlinearBKNMorphism.Schwarz

variable {M : Type*}

section Metric

variable [MetricSpace M]

/-- The portion of a ball outside a smaller ball is uniformly close to it. -/
private theorem close_to_ball
    (h : ∀ x y : M, ∀ r : ℝ, 0 ≤ r → r ≤ dist x y → ∀ ε : ℝ, 0 < ε →
      ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε)
    (x : M) {R r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) (he' : R < r + ε)
    {y : M} (hy : y ∈ closedBall x R) :
    ∃ z ∈ closedBall x r, dist y z < ε := by
  rw [mem_closedBall,dist_comm] at hy
  rcases le_total (dist x y) r with hxy | hxy
  · exact ⟨y,mem_closedBall.mpr ((dist_comm _ _).le.trans hxy),by simpa⟩
  obtain ⟨z,hz,hzy⟩ := h x y r hr hxy (r + ε - R) (by linarith)
  refine ⟨z,?_,?_⟩
  · rw [mem_closedBall,dist_comm,hz]
  · rw [dist_comm]
    linarith

/-- The metric form of Hopf–Rinow for spaces admitting approximate cuts. -/
theorem properSpace_of_path_splitting [CompleteSpace M] [LocallyCompactSpace M]
    (h : ∀ x y : M, ∀ r : ℝ, 0 ≤ r → r ≤ dist x y → ∀ ε : ℝ, 0 < ε →
      ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε) :
    ProperSpace M := by
  constructor
  intro x R
  by_contra hn
  let S := {r : ℝ | 0 ≤ r ∧ IsCompact (closedBall x r)}
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl,by simp⟩
  have hb : BddAbove S := by
    refine ⟨R,fun r hr => ?_⟩
    by_contra! hR
    exact hn (hr.2.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall hR.le))
  have hp := le_csSup hb h0
  have hc : IsCompact (closedBall x (sSup S)) := by
    refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_,isClosed_closedBall.isComplete⟩
    rw [Metric.totallyBounded_iff]
    intro ε he
    obtain ⟨r,hr,hre⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨0,h0⟩)
      (show sSup S - ε/2 < sSup S by linarith)
    obtain ⟨T,_,ht,hcov⟩ := hr.2.finite_cover_balls (half_pos he)
    refine ⟨T,ht,?_⟩
    intro y hy
    obtain ⟨z,hz,hzy⟩ := close_to_ball h x hr.1 (half_pos he) (by linarith) hy
    obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion₂.mpr ⟨w,hw,mem_ball.mpr (by
      linarith [dist_triangle y z w,mem_ball.mp hzw])⟩
  obtain ⟨δ,hδ,hc'⟩ := hc.exists_isCompact_cthickening
  have hs : sSup S + δ/2 ∈ S := by
    refine ⟨by linarith, hc'.of_isClosed_subset isClosed_closedBall ?_⟩
    intro y hy
    obtain ⟨z,hz,hzy⟩ := close_to_ball h x hp hδ (by linarith) hy
    exact mem_cthickening_of_dist_le y z _ _ hz hzy.le
  linarith [le_csSup hb hs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

/-- Cut an almost shortest path at an arbitrary distance from its starting point. -/
theorem split_riemannian_path (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hd : letI := metricENorm g
          ∀ x y : M, edist x y = riemannianEDist 𝓘(ℝ,E) x y)
    (x y : M) (r : ℝ) (hr : 0 ≤ r) (hry : r ≤ dist x y) (ε : ℝ) (hε : 0 < ε) :
    ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε := by
  let := metricENorm g
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,E) x) := metricSMul g
  have hp : 0 < dist x y + ε := add_pos_of_nonneg_of_pos dist_nonneg hε
  have h : riemannianEDist 𝓘(ℝ,E) x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← hd,edist_dist,ENNReal.ofReal_lt_ofReal_iff hp]
    exact lt_add_of_pos_right _ hε
  obtain ⟨γ,hx,hy,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt h
  have hc : ContinuousOn (fun t => dist x (γ t)) (Icc (0:ℝ) 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have ht : r ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
    rw [hx,hy,dist_self]
    exact ⟨hr,hry⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc ht
  change dist x (γ t) = r at he
  have hs := add_le_add
    (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hx rfl ht.1)
    (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) rfl hy ht.2)
  rw [pathELength_add ht.1 ht.2,← hd,← hd,edist_dist,edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hs
  have hl' := (ENNReal.ofReal_lt_ofReal_iff hp).mp (hs.trans_lt hl)
  exact ⟨γ t,he,by linarith⟩

theorem hopf_rinow [CompleteSpace M] [LocallyCompactSpace M]
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hd : letI := metricENorm g
          ∀ x y : M, edist x y = riemannianEDist 𝓘(ℝ,E) x y) :
    ProperSpace M ∧ ∀ x y : M, ∃ c, IsMinimizingSegment dist x y c := by
  have h := properSpace_of_path_splitting (split_riemannian_path g hd)
  exact ⟨h,exists_minimizingSegment (approximateMidpoint g hd)⟩

end Metric

open Subfibrations Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T3Space M]
    [PreconnectedSpace M] {J : AlmostComplex E M} {Ω : TwoForm E M}

/-- The real bilinear form from Ω induces the same path lengths as its
Hermitian tangent bundle norm. -/
theorem hermitian_edist (h : Hermitian J Ω) (hJ : J.Continuous) :
    letI := h.metricSpace hJ
    letI := metricENorm (J.realForm Ω)
    ∀ x y : M, edist x y = riemannianEDist 𝓘(ℝ,E) x y := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x) :=
    ⟨(h.riemannianMetric hJ).toRiemannianMetric⟩
  have he : (fun x : M => (inferInstance : ENorm (TangentSpace 𝓘(ℝ,E) x))) =
      metricENorm (J.realForm Ω) := by
    funext x
    apply congrArg ENorm.mk
    funext v
    change ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (inner ℝ v v))
    rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact (ofReal_norm _).symm
  rw [← he]
  intro x y
  rfl

/-- Completeness of the Hermitian metric gives both compact closed
balls and minimizing segments, with no transitivity assumption. -/
theorem hermitian_hopf_rinow (h : Hermitian J Ω) (hJ : J.Continuous)
    (hc : h.Complete hJ) :
    letI := h.metricSpace hJ
    ProperSpace M ∧ ∀ x y : M, ∃ c, IsMinimizingSegment dist x y c := by
  let _ := h.metricSpace hJ
  let _ := ChartedSpace.locallyCompactSpace E M
  let _ : CompleteSpace M := (h.complete_iff hJ).mp hc
  exact hopf_rinow (J.realForm Ω) (hermitian_edist h hJ)

end NonlinearBKNMorphism.Schwarz

