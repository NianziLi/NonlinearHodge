import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFiniteJetEquation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalizedSource
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatDefectCancellation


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

variable (b : Fin P.count → E → F)

/-- The fixed part of the local jet for a restart. Its last component
is minus the metric Laplacian, so adding it to the residual implements
the inhomogeneous equation for the increment. -/
def backgroundJet (i : Fin P.count) (x : E) : HeatJet E F :=
  (b i x,fderiv ℝ (b i) x,-metricLaplacian (metricInChart g (P.patch i).p) (b i) x (c i x))

def restartedSection (w : Fin P.count → E × ℝ → F) (i : Fin P.count) (z : E × ℝ) : F :=
  b i z.1 + P.localSum L w i z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ S] in
/-- At a previous solution slice the last jet entry can be evaluated
using only the value, first spatial derivative and velocity. -/
lemma backgroundJet_eq_velocity (C : GeodesicallyComplete m)
    {v : Fin P.count → E × ℝ → F} (i : Fin P.count) (x : E) (t : ℝ)
    (hv : frameEquation C g f (P.patch i).p (P.patch i).y (c i) (v i) x t) :
    (P.backgroundJet g c (fun j z => v j (z,t)) i x).2.2 =
      P.jetDemand g c C i x (v i (x,t),fderiv ℝ (fun z => v i (z,t)) x,0) -
        deriv (fun s => v i (x,s)) t := by
  unfold frameEquation at hv
  simp only [backgroundJet,jetDemand,metricLaplacian,hv.deriv,sub_zero]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma metricLaplacian_add (G : E → Bil E) (d : Fin (Module.finrank ℝ E) → E)
    {V W : E → F} {x : E} (hV : ContDiffAt ℝ 2 V x) (hW : ContDiffAt ℝ 2 W x) :
    metricLaplacian G (fun z => V z + W z) x d =
      metricLaplacian G V x d + metricLaplacian G W x d := by
  let K : Bool → E → F := fun i => if i then V else W
  have hK (i : Bool) : ContDiffAt ℝ 2 (K i) x := by cases i <;> assumption
  simpa only [Fintype.sum_bool,K,ite_true,Bool.false_eq_true,ite_false] using
    metricLaplacian_sum G d hK

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma shifted_sum {G : E → Bil E} {d : Fin (Module.finrank ℝ E) → E}
    {W : E × ℝ → F} {V : E → F} {x : E} {t : ℝ} {U : F} {B : HeatJet E F}
    (hV : ContDiffAt ℝ 2 V x) (hW : ContDiffAt ℝ 2 (fun z => W (z,t)) x)
    (he : W (x,t) = B.1) (hd : fderiv ℝ (fun z => W (z,t)) x = B.2.1)
    (ht : HasDerivAt (fun s => W (x,s))
      (metricLaplacian G (fun z => W (z,t)) x d + U + B.2.2) t) :
    let v := fun z : E × ℝ => V z.1 + W z
    let J := B + (V x,fderiv ℝ V x,-metricLaplacian G V x d)
    v (x,t) = J.1 ∧ fderiv ℝ (fun z => v (z,t)) x = J.2.1 ∧
    deriv (fun s => v (x,s)) t =
      metricLaplacian G (fun z => v (z,t)) x d + U + J.2.2 := by
  intro v J
  have hk := (hasDerivAt_const t (V x)).add ht
  dsimp only [v,J,Prod.fst_add,Prod.snd_add]
  refine ⟨by rw [he,add_comm],?_,?_⟩
  · rw [fderiv_fun_add (hV.differentiableAt (by norm_num)) (hW.differentiableAt (by norm_num)),
      hd,add_comm]
  · refine hk.deriv.trans ?_
    rw [metricLaplacian_add G d hV hW]
    abel

variable (w u r : Fin P.count → E × ℝ → F)
    {I : Set ℝ} [SimplyConnectedSpace Y] [T2Space Y]

/-- The fixed point condition is imposed on independent local sources.
It implies both compatibility and the PDE for the assembled maps.
The spatial background b is allowed to be a previous solution slice. -/
theorem flow_of_local_sources
    (C : GeodesicallyComplete m) (hn : NPC m) (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (ho : IsOpen I)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      SpatialFrame (metricInChart g (P.patch i).p) x (c i x))
    (hb : P.Coherent L (fun i z => b i z.1) I)
    (hb' : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      ContDiffAt ℝ ∞ (b i) x)
    (hw : ∀ t ∈ I, ∀ i x, ContDiffAt ℝ ∞ (w i) (x,t))
    (ht : ∀ t ∈ I, ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      HasDerivAt (fun s => w i (x,s))
        (metricLaplacian (metricInChart g (P.patch i).p) (fun y => w i (y,t)) x (c i x)
          + u i (x,t) + r i (x,t)) t)
    (hu : ∀ t ∈ I, ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      u i (x,t) = P.localSource g c C i x
        (P.rebuildJet L g c w r i x t + P.backgroundJet g c b i x)) :
    ∃ (U : D × ℝ → Y) (e q : S × ℝ → ℝ),
      MetricHeatFlowOn g m U (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) I ∧
      (∀ (γ : Γ) d t, t ∈ I → U (γ • d,t) = L γ (U (d,t))) ∧
      (∀ z, 0 ≤ e z) ∧ (∀ z, 0 ≤ q z) ∧
      ∀ (i : Fin P.count) (x : E) (t : ℝ),
        x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
        U ((P.patch i).lift x,t) = heatCoordinates C f (P.patch i).p (P.patch i).y
          (x,b i x + P.localSum L w i (x,t)) := by
  let : ContinuousConstSMul Γ D := ⟨fun γ => (hd γ).smooth.continuous⟩
  let v := P.restartedSection L b w
  have hv : P.Coherent L v I := by
    intro i j x t hi A B hx ha hq
    change b j (A.shift B x) + _ = A.transport B L x (b i x + _)
    rw [map_add]
    exact congrArg₂ (· + ·) (hb i j x t hi hx ha hq)
      (P.localSum_coherent H C hn w I i j x t hi hx ha hq)
  have hs (i : Fin P.count) (x : E) (t : ℝ)
      (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (hi : t ∈ I) :
      ContDiffAt ℝ ∞ (P.localSum L w i) (x,t) :=
    P.localSum_smooth H (ball_subset_ball (by linarith [(P.patch i).hr]) hx) (hw t hi)
  have hvs (i : Fin P.count) (x : E) (t : ℝ)
      (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (hi : t ∈ I) :
      ContDiffAt ℝ ∞ (v i) (x,t) :=
    ((hb' i x hx).comp (x,t) (f:=Prod.fst) contDiffAt_fst).add (hs i x t hx hi)
  refine P.metricFlowOfSections C hn H hg hm hd ho hv hvs ?_
  intro i x t hx hi
  refine ⟨c i,hc i x hx,P.defect_cancellation C hn H hg hm hd ho hc hv hvs (u:=u) ?_ hx hi⟩
  intro j y s hy hj
  have hw' (k : Fin P.count) (z : E) (_ : z ∈ ball (P.patch k).center (2*(P.patch k).r)) :
      ContDiffAt ℝ 2 (fun a => w k (a,s)) z :=
    ((hw s hj k z).comp z (f:=fun a => (a,s)) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (by simp)
  obtain ⟨e₀,e₁,e₂⟩ := P.rebuild_equation L g c w u r H hg hd hc hw' (ht s hj) hy
  have hs' : ContDiffAt ℝ 2 (fun a => P.localSum L w j (a,s)) y :=
    ((hs j y s hy hj).comp y (f:=fun a => (a,s))
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
  let J := P.rebuildJet L g c w r j y s + P.backgroundJet g c b j y
  have hJ : v j (y,s) = J.1 ∧ fderiv ℝ (fun z => v j (z,s)) y = J.2.1 ∧
      deriv (fun a => v j (y,a)) s =
        metricLaplacian (metricInChart g (P.patch j).p) (fun z => v j (z,s)) y (c j y) +
          P.localSum L u j (y,s) + J.2.2 :=
    shifted_sum (W:=P.localSum L w j) (B:=P.rebuildJet L g c w r j y s)
      ((hb' j y hy).of_le (by simp)) hs' e₀ e₁ e₂
  rw [hu s hj j y hy,P.localSource_apply g c C j hy]
  apply congrArg (fun a : F => P.χ j ((P.patch j).base.symm y) • a)
  change P.jetDemand g c C j y J = _
  unfold HeatPatch.frameError jetDemand
  rw [hJ.2.2]
  unfold metricLaplacian
  rw [hJ.1,hJ.2.1]
  abel

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
