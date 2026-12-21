import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSectionFlow

/-!
# Coordinates for restarting an equivariant heat flow

The inverse exponential in the fixed frame along the reference map
turns a solution back into a coherent family of smooth section values.
The coordinate section equation holds in every orthonormal frame.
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
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F] [T2Space Y]
    [SimplyConnectedSpace Y] {Γ : Type*} [Group Γ] [MulAction Γ D]
    {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}

namespace HeatCover

variable (P : HeatCover E F π f) (C : GeodesicallyComplete m) (hn : NPC m)
    (H : HeatDeck (E:=E) π f m L) {I : Set ℝ} {u : D × ℝ → Y}

/-- Components, in the frame along the reference map, of the logarithm
of the varying map in patch i. -/
def restartCoordinates (u : D × ℝ → Y) (i : Fin P.count) (z : E × ℝ) : F :=
  logInFrame C hn (P.patch i).y (f ((P.patch i).lift z.1))
    (u ((P.patch i).lift z.1,z.2))

/-- Exponentiation recovers the given solution on the entire patch. -/
lemma restartCoordinates_exp (u : D × ℝ → Y) (i : Fin P.count) (x : E) (t : ℝ)
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r)) :
    heatCoordinates C f (P.patch i).p (P.patch i).y (x,P.restartCoordinates C hn u i (x,t)) =
      u ((P.patch i).lift x,t) :=
  expInFrame_logInFrame C hn ((P.patch i).target x (ball_subset_closedBall hx)) _

include H in
/-- Equivariance gives the linear transition rule for the logarithms. -/
theorem restartCoordinates_coherent
    (he : ∀ (γ : Γ) d t, t ∈ I → u (γ • d,t) = L γ (u (d,t))) :
    P.Coherent L (P.restartCoordinates C hn u) I := by
  intro i j x t ht A B hx _ _
  let γ := deckBetween Γ (A.lift x) (B.lift (A.shift B x))
  have hγ : B.lift (A.shift B x) = γ • A.lift x := (H.between (A.shift_sheet B hx)).symm
  have ha : f (A.lift x) ∈ (chartAt F A.y).source := A.target _ (ball_subset_closedBall hx.1)
  have hb : L γ (f (A.lift x)) ∈ (chartAt F B.y).source := by
    rw [← H.equivariant,← hγ]
    exact B.target _ (ball_subset_closedBall (A.shift_mem B hx).1)
  change logInFrame C hn B.y (f (B.lift (A.shift B x))) (u (B.lift (A.shift B x),t)) =
    A.transport B L x (logInFrame C hn A.y (f (A.lift x)) (u (A.lift x,t)))
  rw [HeatPatch.transport_eq H A B hγ,hγ,H.equivariant,he _ _ _ ht]
  exact logInFrame_natural C hn (H.action γ) ha hb _

variable [IsManifold 𝓘(ℝ,E) ∞ D] {g : D → Bil E} {a b : D × ℝ → ℝ}

include H in
/-- Joint regularity throughout the chart, including a collar outside
the doubled ball. -/
theorem restartCoordinates_smooth_large (ho : IsOpen I) (h : MetricHeatFlowOn g m u a b I)
    (i : Fin P.count) (x : E) (t : ℝ)
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r)) (ht : t ∈ I) :
    ContDiffAt ℝ ∞ (P.restartCoordinates C hn u i) (x,t) := by
  let A := P.patch i
  have hx' := A.inside (ball_subset_closedBall hx)
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A.lift x :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E A.p).open_target.mem_nhds hx')
  have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst (x,t) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd (x,t) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have ha : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ (fun z => f (A.lift z.1)) (x,t) :=
    (H.smooth _).comp (x,t) (hs.comp (x,t) h₁)
  have hb : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ (fun z => u (A.lift z.1,z.2)) (x,t) :=
    (h.smooth.contMDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,ht⟩)).comp (x,t)
      ((hs.comp (x,t) h₁).prodMk h₂)
  exact logInFrame_smooth C hn ha hb (A.target x (ball_subset_closedBall hx))

include H in
theorem restartCoordinates_smooth (ho : IsOpen I) (h : MetricHeatFlowOn g m u a b I)
    (i : Fin P.count) (x : E) (t : ℝ)
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (ht : t ∈ I) :
    ContDiffAt ℝ ∞ (P.restartCoordinates C hn u i) (x,t) :=
  P.restartCoordinates_smooth_large C hn H ho h i x t
    (ball_subset_ball (by linarith [(P.patch i).hr]) hx) ht

include H in
/-- At every point of the full patch the section coordinates solve
the local equation in any prescribed spatial orthonormal frame. -/
theorem restartCoordinates_equation_large (hg : IsSmoothRiemannianMetric E g)
    (hm : IsSmoothRiemannianMetric F m) (ho : IsOpen I) (h : MetricHeatFlowOn g m u a b I)
    (i : Fin P.count) (x : E) (t : ℝ)
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r)) (ht : t ∈ I)
    (c : E → Fin (Module.finrank ℝ E) → E)
    (hc : SpatialFrame (metricInChart g (P.patch i).p) x (c x)) :
    frameEquation C g f (P.patch i).p (P.patch i).y c (P.restartCoordinates C hn u i) x t := by
  let A := P.patch i
  let y := u (A.lift x,t)
  let v := P.restartCoordinates C hn u i
  have hx' := A.inside (ball_subset_closedBall hx)
  have hs := P.restartCoordinates_smooth_large C hn H ho h i x t hx ht
  have hy : heatCoordinates C f A.p A.y (x,v (x,t)) ∈ (chartAt F y).source := by
    rw [P.restartCoordinates_exp C hn u i x t hx]
    exact mem_chart_source F _
  apply (heatFrameEquation_iff C g f A.p A.y hn hm H.smooth c hx'
    (A.target _ (ball_subset_closedBall hx)) hs y hy).mpr
  let w := fun z : E × ℝ => chartAt F y (heatCoordinates C f A.p A.y (z.1,v z))
  let w' := fun z : E × ℝ => chartAt F y (u (A.lift z.1,z.2))
  let G := metricInChart g A.p
  let D' := metricChristoffel (metricInChart m y)
  let K := productChristoffel (metricChristoffel G)
  have he : w =ᶠ[𝓝 (x,t)] w' := by
    filter_upwards [(continuousAt_fst (p:=(x,t))) (isOpen_ball.mem_nhds hx)] with z hz
    exact congrArg (chartAt F y) (P.restartCoordinates_exp C hn u i z.1 z.2 hz)
  have hD := he.fderiv_eq (𝕜:=ℝ)
  have hDD := (he.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
  obtain ⟨d,hd,hEq,_,_⟩ := h.equation A.p y (x,t) ⟨hx',ht⟩ (mem_chart_source F y)
  have hsym : ∀ a b, G x a b = G x b a := by
    intro a b
    have ha := (chartAt E A.p).map_target hx'
    have e := metricInChart_apply g ha a b
    have e' := metricInChart_apply g ha b a
    rw [(chartAt E A.p).right_inv hx'] at e e'
    exact e.trans ((hg.1 _ _ _).trans e'.symm)
  let B := spatialHessian (metricChristoffel G) D' w'
  have hi := hd.metricInvertible hsym
  have ht' := (spatialTrace_eq_frame G x d B (x,t) d hsym hd hd hi).symm.trans
    (spatialTrace_eq_frame G x d B (x,t) (c x) hsym hd hc hi)
  change fderiv ℝ w (x,t) (0,1) = ∑ k, covHess K D' w (x,t) (c x k,0) (c x k,0)
  simp only [covHess,hDD,hD,he.self_of_nhds]
  exact hEq.trans ht'

include H in
/-- In particular the section equation holds on each doubled ball
used for reconstruction. -/
theorem restartCoordinates_equation (hg : IsSmoothRiemannianMetric E g)
    (hm : IsSmoothRiemannianMetric F m) (ho : IsOpen I) (h : MetricHeatFlowOn g m u a b I)
    (i : Fin P.count) (x : E) (t : ℝ)
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (ht : t ∈ I)
    (c : E → Fin (Module.finrank ℝ E) → E)
    (hc : SpatialFrame (metricInChart g (P.patch i).p) x (c x)) :
    frameEquation C g f (P.patch i).p (P.patch i).y c (P.restartCoordinates C hn u i) x t :=
  P.restartCoordinates_equation_large C hn H hg hm ho h i x t
    (ball_subset_ball (by linarith [(P.patch i).hr]) hx) ht c hc

end HeatCover
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
