import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetLocalization

/-!
# A globally smooth localized source

The partition coefficient is supported in the inner patch ball.
The formula uses the available smooth chart data on the doubled ball
and extends by zero. At the boundary of the doubled ball it is already
identically zero on a neighbourhood, uniformly in the jet variable.
-/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [IsManifold 𝓘(ℝ,E) ∞ D]
    {Γ : Type*} [Group Γ] [MulAction Γ D]
    {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}

namespace HeatCover

variable (P : HeatCover E F π f) (g : D → Bil E)
    (c : Fin P.count → E → Fin (Module.finrank ℝ E) → E)
    (C : GeodesicallyComplete m)

open Classical in
/-- The local demand multiplied by the partition coefficient and
extended by zero to the whole model space. -/
def localSource (i : Fin P.count) (x : E) (b : HeatJet E F) : F :=
  if x ∈ ball (P.patch i).center (2*(P.patch i).r) then
    P.χ i ((P.patch i).base.symm x) • P.jetDemand g c C i x b
  else 0

lemma localSource_apply (i : Fin P.count) {x : E}
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (b : HeatJet E F) :
    P.localSource g c C i x b =
      P.χ i ((P.patch i).base.symm x) • P.jetDemand g c C i x b := by
  rw [localSource,ite_eq_left hx]

/-- The support bound is independent of the value of the jet. -/
lemma localSource_support (i : Fin P.count) (x : E)
    (hx : x ∉ ball (P.patch i).center (P.patch i).r) (b : HeatJet E F) :
    P.localSource g c C i x b = 0 := by
  let A := P.patch i
  by_cases h : x ∈ ball A.center (2*A.r)
  · have hx' : x ∈ ball A.center (4*A.r) := ball_subset_ball (by linarith [A.hr]) h
    have ht := (A.projects x (ball_subset_closedBall hx')).1
    have hχ : P.χ i (A.base.symm x) = 0 := by
      by_contra hn
      have hs := (P.inner i (subset_tsupport _ hn)).2
      change A.base (A.base.symm x) ∈ ball A.center A.r at hs
      rw [A.base.right_inv ht] at hs
      exact hx hs
    rw [P.localSource_apply g c C i h b,hχ,zero_smul]
  · rw [localSource,ite_eq_right h]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space Y] [IsManifold 𝓘(ℝ,E) ∞ S]

/-- The local source is jointly smooth in space, value, derivative,
and parabolic residual, including at the extension boundary. -/
theorem localSource_smooth (H : HeatDeck (E:=E) π f m L) (hn : NPC m)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => c i z k) x)
    (i : Fin P.count) :
    ContDiff ℝ ∞ (fun z : E × HeatJet E F => P.localSource g c C i z.1 z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let A := P.patch i
  by_cases hx : z.1 ∈ ball A.center (2*A.r)
  · have h₃ : z.1 ∈ ball A.center (3*A.r) := ball_subset_ball (by linarith [A.hr]) hx
    have h₄ : z.1 ∈ ball A.center (4*A.r) := ball_subset_ball (by linarith [A.hr]) hx
    have ht := (A.projects z.1 (ball_subset_closedBall h₄)).1
    have hb : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A.base.symm z.1 :=
      contMDiffOn_chart_symm.contMDiffAt (A.base.open_target.mem_nhds ht)
    have hχ : ContDiffAt ℝ ∞ (fun x => P.χ i (A.base.symm x)) z.1 :=
      contMDiffAt_iff_contDiffAt.mp ((P.smoothχ i _).comp _ hb)
    have hΓ := (P.metricPatch_smooth g hg (i:=i) h₄).2
    have hd : ContDiffAt ℝ ∞ (fun x => -(∑ k,
        metricChristoffel (metricInChart g A.p) x (c i x k) (c i x k))) z.1 :=
      (ContDiffAt.sum fun k _ => (hΓ.clm_apply (hc i z.1 h₃ k)).clm_apply (hc i z.1 h₃ k)).neg
    have hf := frameReaction_smooth C g f A.p A.y hn hm hg H.smooth (c:=c i)
      (A.inside (ball_subset_closedBall h₄)) (A.target _ (ball_subset_closedBall h₄))
      (hc i z.1 h₃) z.2.1 z.2.2.1
    have hp : ContDiffAt ℝ ∞
        (fun w : E × HeatJet E F => (w.1,w.2.1,w.2.2.1)) z :=
      contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.fst)
    have hf' := hf.comp z (f:=fun w : E × HeatJet E F => (w.1,w.2.1,w.2.2.1)) hp
    have hD : ContDiffAt ℝ ∞ (fun w : E × HeatJet E F =>
        P.jetDemand g c C i w.1 w.2) z :=
      (hf'.sub (contDiffAt_snd.snd.fst.clm_apply
        (hd.comp z contDiffAt_fst))).sub contDiffAt_snd.snd.snd
    apply ((hχ.comp z contDiffAt_fst).smul hD).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p:=z)) (isOpen_ball.mem_nhds hx)] with w hw
    exact P.localSource_apply g c C i hw _
  · have hz : z.1 ∈ (closedBall A.center A.r)ᶜ :=
      fun h => hx (closedBall_subset_ball (by linarith [A.hr]) h)
    apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p:=z)) (isClosed_closedBall.isOpen_compl.mem_nhds hz)]
      with w hw
    exact P.localSource_support g c C i w.1 (fun h => hw (ball_subset_closedBall h)) _

end HeatCover
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
