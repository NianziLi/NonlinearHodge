import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSpatialFrameErrorChange
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalSourceSystem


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
/-- Spatial smoothness and time differentiability already suffice for
the overlap identity of the heat defect. -/
theorem spatial_defect_coherent (C : GeodesicallyComplete m) (hn : NPC m)
    (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (ho : IsOpen I)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      SpatialFrame (metricInChart g (P.patch i).p) x (c i x))
    (hv : P.Coherent L v I)
    (hs : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      t ∈ I → ContDiffAt ℝ ∞ (fun z => v i (z,t)) x)
    (htime : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      t ∈ I → DifferentiableAt ℝ (fun s => v i (x,s)) t) :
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
  exact A.frameError_change_spatial B C hn H hg hm hd hx (hc i x ha) (hc j _ hb)
    (hs i _ _ ha ht) (hs j _ _ hb ht) (htime i x t ha ht) he

/-- Cancellation before proving higher time regularity. -/
theorem spatial_defect_cancellation (C : GeodesicallyComplete m) (hn : NPC m)
    (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (ho : IsOpen I)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      SpatialFrame (metricInChart g (P.patch i).p) x (c i x))
    (hv : P.Coherent L v I)
    (hs : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      t ∈ I → ContDiffAt ℝ ∞ (fun z => v i (z,t)) x)
    (htime : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      t ∈ I → DifferentiableAt ℝ (fun s => v i (x,s)) t)
    (hu : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      t ∈ I → u i (x,t) = P.χ i ((P.patch i).base.symm x) •
        (P.localSum L u i (x,t) - (P.patch i).frameError C g (c i) (v i) x t))
    {i : Fin P.count} {x : E} {t : ℝ}
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (ht : t ∈ I) :
    frameEquation C g f (P.patch i).p (P.patch i).y (c i) (v i) x t := by
  let W := fun j (z : E × ℝ) =>
    P.localSum L u j z - (P.patch j).frameError C g (c j) (v j) z.1 z.2
  have he := P.spatial_defect_coherent C hn H hg hm hd ho hc hv hs htime
  have hw : P.Coherent L W I := by
    intro j k a s h A B ha hj hk
    unfold W
    rw [map_sub]
    exact congrArg₂ (· - ·) (P.localSum_coherent H C hn u I j k a s h ha hj hk)
      (he j k a s h ha hj hk)
  have h := P.weighted_identity hw hu hx ht
  have hder := htime i x t hx ht
  apply ((P.patch i).frameError_eq_zero_iff C g (c i) (v i) x t hder).mp
  change P.localSum L u i (x,t) =
    P.localSum L u i (x,t) - (P.patch i).frameError C g (c i) (v i) x t at h
  exact (sub_eq_self.mp h.symm)


end HeatCover

namespace HeatCover
variable (P : HeatCover E F π f) (L : Γ → Y → Y) (g : D → Bil E)
  (c : Fin P.count → E → Fin (Module.finrank ℝ E) → E) (b : Fin P.count → E → F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma laplacian_add_trace (G : E → Bil E) (d : Fin (Module.finrank ℝ E) → E)
    {V W : E → F} {x : E} (hV : ContDiffAt ℝ 2 V x) (hW : ContDiffAt ℝ 2 W x) :
    metricLaplacian G (fun z => V z + W z) x d =
      metricLaplacian G V x d + metricLaplacian G W x d := by
  let K : Bool → E → F := fun i => if i then V else W
  have hK (i : Bool) : ContDiffAt ℝ 2 (K i) x := by cases i <;> assumption
  simpa only [Fintype.sum_bool,K,ite_true,Bool.false_eq_true,ite_false] using
    metricLaplacian_sum G d hK

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma shifted_slice_sum {G : E → Bil E} {d : Fin (Module.finrank ℝ E) → E}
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
    rw [laplacian_add_trace G d hV hW]
    abel

variable (w u r : Fin P.count → E × ℝ → F)
    {I : Set ℝ}

/-- The fixed point condition is imposed on independent local sources.
It implies both compatibility and the PDE for the assembled maps.
The spatial background b is allowed to be a previous solution slice. -/
theorem spatial_equation_of_local_sources
    (C : GeodesicallyComplete m) (hn : NPC m) (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (ho : IsOpen I)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      SpatialFrame (metricInChart g (P.patch i).p) x (c i x))
    (hb : P.Coherent L (fun i z => b i z.1) I)
    (hb' : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      ContDiffAt ℝ ∞ (b i) x)
    (hw : ∀ t ∈ I, ∀ i x, ContDiffAt ℝ ∞ (fun z => w i (z,t)) x)
    (ht : ∀ t ∈ I, ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      HasDerivAt (fun s => w i (x,s))
        (metricLaplacian (metricInChart g (P.patch i).p) (fun y => w i (y,t)) x (c i x)
          + u i (x,t) + r i (x,t)) t)
    (hu : ∀ t ∈ I, ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      u i (x,t) = P.localSource g c C i x
        (P.rebuildJet L g c w r i x t + P.backgroundJet g c b i x)) :
    P.Coherent L (P.restartedSection L b w) I ∧
      ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
        frameEquation C g f (P.patch i).p (P.patch i).y (c i)
          (P.restartedSection L b w i) x t := by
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
      ContDiffAt ℝ ∞ (fun y => P.localSum L w i (y,t)) x := by
    let W := fun j (p : E × ℝ) => w j (p.1,t)
    have hw' (j : Fin P.count) (y : E) : ContDiffAt ℝ ∞ (W j) (y,t) :=
      (hw t hi j y).comp (y,t) (f:=Prod.fst) contDiffAt_fst
    have hx4 : x ∈ ball (P.patch i).center (4*(P.patch i).r) :=
      ball_subset_ball (by linarith [(P.patch i).hr]) hx
    exact (P.localSum_smooth H hx4 hw').comp x (f:=fun y => (y,t))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hvs (i : Fin P.count) (x : E) (t : ℝ)
      (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (hi : t ∈ I) :
      ContDiffAt ℝ ∞ (fun y => v i (y,t)) x :=
    (hb' i x hx).add (hs i x t hx hi)
  have hw' {s : ℝ} (hj : s ∈ I) (k : Fin P.count) (z : E)
      (_ : z ∈ ball (P.patch k).center (2*(P.patch k).r)) :
      ContDiffAt ℝ 2 (fun a => w k (a,s)) z := (hw s hj k z).of_le (by simp)
  have htime (i : Fin P.count) (x : E) (t : ℝ)
      (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) (hi : t ∈ I) :
      DifferentiableAt ℝ (fun s => v i (x,s)) t :=
    (differentiableAt_const (b i x)).add
      (P.rebuild_equation L g c w u r H hg hd hc (hw' hi) (ht t hi) hx).2.2.differentiableAt
  refine ⟨hv,?_⟩
  intro i x t hx hi
  refine P.spatial_defect_cancellation C hn H hg hm hd ho hc hv hvs htime (u:=u) ?_ hx hi
  intro j y s hy hj
  obtain ⟨e₀,e₁,e₂⟩ := P.rebuild_equation L g c w u r H hg hd hc (hw' hj) (ht s hj) hy
  have hs' : ContDiffAt ℝ 2 (fun a => P.localSum L w j (a,s)) y :=
    (hs j y s hy hj).of_le (by simp)
  let J := P.rebuildJet L g c w r j y s + P.backgroundJet g c b j y
  have hJ : v j (y,s) = J.1 ∧ fderiv ℝ (fun z => v j (z,s)) y = J.2.1 ∧
      deriv (fun a => v j (y,a)) s =
        metricLaplacian (metricInChart g (P.patch j).p) (fun z => v j (z,s)) y (c j y) +
          P.localSum L u j (y,s) + J.2.2 :=
    shifted_slice_sum (W:=P.localSum L w j) (B:=P.rebuildJet L g c w r j y s)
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
