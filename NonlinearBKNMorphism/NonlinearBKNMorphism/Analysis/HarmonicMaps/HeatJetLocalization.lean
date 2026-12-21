import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalizedWeights
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoefficientJet
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPatchIsometry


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

namespace HeatCover
variable (P : HeatCover E F π f)
  (L : Γ → Y → Y) (g : D → Bil E)
  (c : Fin P.count → E → Fin (Module.finrank ℝ E) → E)

/-- Position-dependent linear coefficient for the j-th potential in
the i-th local equation. The third entry contains the heat remainder
and the differentiated cutoff and frame terms. -/
def jetBlock (i j : Fin P.count) : E → HeatJet E F →L[ℝ] HeatJet E F :=
  coefficientJet (metricInChart g (P.patch i).p) (c i)
    (P.weight L i j) ((P.patch i).shift (P.patch j))

/-- Rebuild the value, first differential and heat remainder by a finite sum. -/
def rebuildJet (w r : Fin P.count → E × ℝ → F) (i : Fin P.count) (x : E) (t : ℝ) :
    HeatJet E F :=
  ∑ j, let y := (P.patch i).shift (P.patch j) x
       P.jetBlock L g c i j x (w j (y,t),fderiv ℝ (fun z => w j (z,t)) y,r j (y,t))

/-- Required source in patch i. The drift in the scalar heat operator
is subtracted from the frame reaction before correcting the residual. -/
def jetDemand (C : GeodesicallyComplete m) (i : Fin P.count) (x : E) (b : HeatJet E F) : F :=
  frameReaction C g f (P.patch i).p (P.patch i).y (c i) x b.1 b.2.1 -
    b.2.1 (-(∑ k, metricChristoffel (metricInChart g (P.patch i).p)
      x (c i x k) (c i x k))) - b.2.2

omit [IsManifold 𝓘(ℝ,E) ∞ S] [IsManifold 𝓘(ℝ,F) ∞ Y] in
lemma jetBlock_zero {i j : Fin P.count} {x : E}
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r))
    (h : x ∉ (P.patch i).overlapSet (P.patch j)) : P.jetBlock L g c i j x = 0 :=
  coefficientJet_zero _ _ _ (P.weight_zero_near L hx h)

omit [IsManifold 𝓘(ℝ,F) ∞ Y] in
lemma shift_continuous (i j : Fin P.count) (x : E)
    (hx : x ∈ ball (P.patch i).center (3*(P.patch i).r))
    (hne : P.jetBlock L g c i j x ≠ 0) :
    ContinuousAt ((P.patch i).shift (P.patch j)) x := by
  have hx' : x ∈ ball (P.patch i).center (4*(P.patch i).r) :=
    ball_subset_ball (by linarith [(P.patch i).hr]) hx
  have hm : x ∈ (P.patch i).overlapSet (P.patch j) := by
    by_contra hn
    exact hne (P.jetBlock_zero L g c hx' hn)
  exact ((P.patch i).shift_smooth (P.patch j) hm).continuousAt

omit [IsManifold 𝓘(ℝ,E) ∞ S] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F] in
lemma metricPatch_smooth (hg : IsSmoothRiemannianMetric E g) {i : Fin P.count} {x : E}
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r)) :
    ContDiffAt ℝ ∞ (metricInChart g (P.patch i).p) x ∧
    ContDiffAt ℝ ∞ (metricChristoffel (metricInChart g (P.patch i).p)) x := by
  have ha := (P.patch i).inside (ball_subset_closedBall hx)
  have hr := (chartAt E (P.patch i).p).map_target ha
  have hs := metricInChart_smooth hg _ _ hr
  have hΓ := contDiffAt_metricChristoffel hs (metricInChart_isInvertible g hg.2.1 hr)
  rw [(chartAt E (P.patch i).p).right_inv ha] at hs hΓ
  exact ⟨hs,hΓ⟩

theorem jetBlock_smooth [ContinuousConstSMul Γ D] (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => c i z k) x)
    (i j : Fin P.count) :
    ContDiffOn ℝ ∞ (P.jetBlock L g c i j) (ball (P.patch i).center (3*(P.patch i).r)) := by
  intro x hx
  have hx' : x ∈ ball (P.patch i).center (4*(P.patch i).r) :=
    ball_subset_ball (by linarith [(P.patch i).hr]) hx
  apply ContDiffAt.contDiffWithinAt
  by_cases h : x ∈ (P.patch i).overlapSet (P.patch j)
  · exact coefficientJet_smooth (P.metricPatch_smooth g hg hx').2
      (hc i x hx) (P.weight_smooth H j hx') ((P.patch i).shift_smooth (P.patch j) h)
  · apply (contDiffAt_const (c := (0 : HeatJet E F →L[ℝ] HeatJet E F))).congr_of_eventuallyEq
    filter_upwards [(P.weight_zero_near L hx' h).eventuallyEq_nhds] with z hz
    exact coefficientJet_zero _ _ _ hz

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
