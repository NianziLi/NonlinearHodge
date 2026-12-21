import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPatchTransport

/-!
# Metric compatibility of overlapping source patches

The change of base coordinates agrees locally with the coordinate
expression of a single isometric deck transformation. This proves the
metric pullback formula on the open overlap, even if it is disconnected.
-/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open CompactRealFormMetricDescent Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,E) ∞ D]
    {Γ : Type*} [Group Γ] [MulAction Γ D]
    {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y} {g : D → Bil E}

namespace HeatPatch

variable (H : HeatDeck (E:=E) π f m L)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d : D => γ • d))
    (P Q : HeatPatch E F π f)

include H hd in
/-- The coordinate shift pulls the metric in the second lifted chart
back to the metric in the first lifted chart. -/
theorem shift_isometry {x : E} (hx : x ∈ P.overlapSet Q) (a b : E) :
    metricInChart g P.p x a b = metricInChart g Q.p (P.shift Q x)
      (fderiv ℝ (P.shift Q) x a) (fderiv ℝ (P.shift Q) x b) := by
  let : ContinuousConstSMul Γ D := ⟨fun γ => (hd γ).smooth.continuous⟩
  obtain ⟨γ,hγ,-⟩ := P.overlap_local Q H.proj H.invariant H.transitive hx
  let T : D → D := fun d => γ • d
  have he : P.shift Q =ᶠ[𝓝 x] mapCoords E T P.p Q.p := by
    filter_upwards [hγ,(P.open_overlapSet Q).mem_nhds hx] with z hz h
    have hq := Q.inside (ball_subset_closedBall (P.shift_mem Q h).1)
    change P.shift Q z = chartAt E Q.p (γ • P.lift z)
    rw [← hz]
    exact ((chartAt E Q.p).right_inv hq).symm
  have hp := P.inside (ball_subset_closedBall hx.1)
  have hq := Q.inside (ball_subset_closedBall (P.shift_mem Q hx).1)
  have ha : P.lift x ∈ (chartAt E P.p).source := (chartAt E P.p).map_target hp
  have hb : T (P.lift x) ∈ (chartAt E Q.p).source := by
    rw [show T (P.lift x) = Q.lift (P.shift Q x) from hγ.self_of_nhds.symm]
    exact (chartAt E Q.p).map_target hq
  have hx' : chartAt E P.p (P.lift x) = x := (chartAt E P.p).right_inv hp
  have hm := metricInChart_apply g ha a b
  have hs : HeatIsometry g T := hd γ
  have hf (v : E) := frameTransition_differential hs.smooth ha hb v
  unfold frameTransition at hf
  rw [hx'] at hm hf
  rw [hm,he.fderiv_eq,he.self_of_nhds]
  change _ = metricInChart g Q.p (chartAt E Q.p (T (P.lift x))) _ _
  rw [metricInChart_apply g hb,hf,hf,hs.metric]

include H hd in
/-- The whole metric identity holds throughout a neighbourhood,
so it can also be differentiated. -/
theorem shift_isometry_nhds {x : E} (hx : x ∈ P.overlapSet Q) :
    ∀ᶠ z in 𝓝 x, ∀ a b, metricInChart g P.p z a b = metricInChart g Q.p (P.shift Q z)
      (fderiv ℝ (P.shift Q) z a) (fderiv ℝ (P.shift Q) z b) := by
  filter_upwards [(P.open_overlapSet Q).mem_nhds hx] with z hz
  exact shift_isometry H hd P Q hz

end HeatPatch
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
