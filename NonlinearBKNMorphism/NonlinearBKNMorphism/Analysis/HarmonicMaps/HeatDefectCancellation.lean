import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatWeightPartition
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameErrorChange


noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open Metric
variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  {Γ : Type*} [Group Γ] [MulAction Γ D]
  {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,E) ∞ S]
  [T2Space Y] [SimplyConnectedSpace Y]

namespace HeatCover
variable (P : HeatCover E F π f)
  {g : D → Bil E} {I : Set ℝ}
  {c : Fin P.count → E → Fin (Module.finrank ℝ E) → E}
  {v u : Fin P.count → E × ℝ → F}

omit [SimplyConnectedSpace Y] in
/-- The pointwise heat defect transforms as a vector even when the
sections have no prescribed evolution. -/
theorem defect_coherent (C : GeodesicallyComplete m) (hn : NPC m)
    (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (ho : IsOpen I)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      SpatialFrame (metricInChart g (P.patch i).p) x (c i x))
    (hv : P.Coherent L v I)
    (hs : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      t ∈ I → ContDiffAt ℝ ∞ (v i) (x,t)) :
    P.Coherent L (fun i z => (P.patch i).frameError C g (c i) (v i) z.1 z.2) I := by
  intro i j x t ht A B hx ha hb
  have he : ∀ᶠ z : E × ℝ in 𝓝 (x,t),
      v j (A.shift B z.1,z.2) = A.transport B L z.1 (v i z) := by
    have hf : ContinuousAt (fun z : E × ℝ => A.shift B z.1) (x,t) :=
      (A.shift_smooth B hx).continuousAt.comp (f:=Prod.fst) (x:=(x,t)) continuousAt_fst
    have h₁ : ContinuousAt (Prod.fst : E × ℝ → E) (x,t) := continuousAt_fst
    have h₂ : ContinuousAt (Prod.snd : E × ℝ → ℝ) (x,t) := continuousAt_snd
    filter_upwards [h₁ ((A.open_overlapSet B).mem_nhds hx),h₁ (isOpen_ball.mem_nhds ha),
      hf (isOpen_ball.mem_nhds hb),h₂ (ho.mem_nhds ht)] with z hz ha' hb' ht'
    exact hv i j z.1 z.2 ht' hz ha' hb'
  exact A.frameError_change B C hn H hg hm hd hx (hc i x ha) (hc j _ hb)
    (hs i _ _ ha ht) (hs j _ _ hb ht) he

/-- If each local source is the partition-weighted difference between
the assembled source and the heat defect, the defect vanishes. -/
theorem defect_cancellation (C : GeodesicallyComplete m) (hn : NPC m)
    (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (ho : IsOpen I)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      SpatialFrame (metricInChart g (P.patch i).p) x (c i x))
    (hv : P.Coherent L v I)
    (hs : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      t ∈ I → ContDiffAt ℝ ∞ (v i) (x,t))
    (hu : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      t ∈ I → u i (x,t) = P.χ i ((P.patch i).base.symm x) •
        (P.localSum L u i (x,t) - (P.patch i).frameError C g (c i) (v i) x t))
    {i : Fin P.count} {x : E} {t : ℝ}
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (ht : t ∈ I) :
    frameEquation C g f (P.patch i).p (P.patch i).y (c i) (v i) x t := by
  let W := fun j (z : E × ℝ) =>
    P.localSum L u j z - (P.patch j).frameError C g (c j) (v j) z.1 z.2
  have he := P.defect_coherent C hn H hg hm hd ho hc hv hs
  have hw : P.Coherent L W I := by
    intro j k a s h A B ha hj hk
    unfold W
    rw [map_sub]
    exact congrArg₂ (· - ·) (P.localSum_coherent H C hn u I j k a s h ha hj hk)
      (he j k a s h ha hj hk)
  have h := P.weighted_identity hw hu hx ht
  have hder : DifferentiableAt ℝ (fun s => v i (x,s)) t :=
    (hs i x t hx ht).differentiableAt (by simp) |>.comp t
      ((differentiableAt_const x).prodMk differentiableAt_id)
  apply ((P.patch i).frameError_eq_zero_iff C g (c i) (v i) x t hder).mp
  change P.localSum L u i (x,t) =
    P.localSum L u i (x,t) - (P.patch i).frameError C g (c i) (v i) x t at h
  exact (sub_eq_self.mp h.symm)

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
