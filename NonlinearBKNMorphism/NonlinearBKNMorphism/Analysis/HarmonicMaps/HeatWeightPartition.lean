import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalizedWeights

/-!
# Reconstruction by the heat partition of unity

Coherence in the reverse direction identifies a transported summand
with the value in the current patch. Thus the argument needs no extra
geometric hypotheses on the target. The outer cutoff is one wherever
the corresponding partition coefficient is nonzero.
-/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
    [ChartedSpace F Y] {Γ : Type*} [Group Γ] [MulAction Γ D]
    {π : D → S} {f : D → Y} {L : Γ → Y → Y}

namespace HeatCover

/-- Reassembling a coherent field multiplied by the partition
coefficients recovers the field on the doubled patch balls. -/
theorem weighted_identity (P : HeatCover E F π f)
    {u v : Fin P.count → E × ℝ → F} {I : Set ℝ} (hv : P.Coherent L v I)
    (hu : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
      u i (x,t) = P.χ i ((P.patch i).base.symm x) • v i (x,t))
    {i : Fin P.count} {x : E} {t : ℝ}
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (ht : t ∈ I) :
    P.localSum L u i (x,t) = v i (x,t) := by
  let A := P.patch i
  let s := A.base.symm x
  have hx' : x ∈ ball A.center (4*A.r) := ball_subset_ball (by linarith [A.hr]) hx
  calc
    P.localSum L u i (x,t) = ∑ j, P.χ j s • v i (x,t) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      let B := P.patch j
      change P.weight L i j x (u j (A.shift B x,t)) = P.χ j s • v i (x,t)
      have hχ : P.χ j s ≠ 0 → P.ψ j s = 1 :=
        fun h => (P.one j s (subset_tsupport _ h)).self_of_nhds
      by_cases hψ : P.ψ j s = 0
      · have hz : P.χ j s = 0 := by
          by_contra h
          exact zero_ne_one (hψ.symm.trans (hχ h))
        have hw : P.weight L i j x = 0 := by
          by_cases h : x ∈ A.overlapSet B
          · rw [P.weight_of_mem (i:=i) (j:=j) L h,
              show P.ψ j ((P.patch i).base.symm x) = 0 from hψ,zero_smul]
          · exact P.weight_zero L h
        rw [hw,hz,zero_smul]
        rfl
      have hr : s ∈ B.region (2*B.r) := P.outer j (subset_tsupport _ hψ)
      have ho : x ∈ A.overlapSet B :=
        ⟨hx',B.regionMono (by linarith [B.hr]) hr⟩
      have hy : A.shift B x ∈ ball B.center (2*B.r) := hr.2
      have hs : B.base.symm (A.shift B x) = s := B.base.left_inv hr.1
      have he := hv j i (A.shift B x) t ht (A.shift_mem B ho) hy
        (show B.shift A (A.shift B x) ∈ ball A.center (2*A.r) by
          rw [A.shift_left B ho]
          exact hx)
      change v i (B.shift A (A.shift B x),t) =
        B.transport A L (A.shift B x) (v j (A.shift B x,t)) at he
      rw [A.shift_left B ho] at he
      rw [P.weight_of_mem (i:=i) (j:=j) L ho,smul_apply,hu j _ _ hy ht,map_smul]
      change P.ψ j s • P.χ j (B.base.symm (A.shift B x)) •
        B.transport A L (A.shift B x) (v j (A.shift B x,t)) = _
      rw [hs,← he]
      by_cases h : P.χ j s = 0
      · rw [h,zero_smul,smul_zero]
      · rw [hχ h,one_smul]
    _ = v i (x,t) := by rw [← Finset.sum_smul,P.sum,one_smul]

end HeatCover
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
