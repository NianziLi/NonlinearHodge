import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalizedData

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace HeatPatch

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem spatialTrace_at {G : E → Bil E} {Λ : F → F →L[ℝ] F →L[ℝ] F}
    {v v' : E × ℝ → F} {z : E × ℝ} {d : Fin (Module.finrank ℝ E) → E}
    (hd : SpatialFrame G z.1 d) (hs : SpatialEquation G Λ v z)
    (he : v =ᶠ[𝓝 z] v') :
    fderiv ℝ v' z (0,1) = ∑ i, covHess (productChristoffel (metricChristoffel G)) Λ
      v' z (d i,0) (d i,0) := by
  obtain ⟨c,hc,h⟩ := hs
  have hsym (a b : E) : G z.1 a b = G z.1 b a := by
    calc
      _ = G z.1 a (∑ i, G z.1 b (c i) • c i) := congrArg (G z.1 a) (hc.expand b).symm
      _ = G z.1 b (∑ i, G z.1 a (c i) • c i) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = _ := congrArg (G z.1 b) (hc.expand a)
  let B := spatialHessian (metricChristoffel G) Λ v
  have hi := hc.metricInvertible hsym
  have ht := (spatialTrace_eq_frame G z.1 c B z c hsym hc hc hi).symm.trans
    (spatialTrace_eq_frame G z.1 c B z d hsym hc hd hi)
  simp only [covHess, ← he.self_of_nhds, ← he.fderiv_eq (𝕜 := ℝ),
    ← (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  exact h.trans ht

variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  [ChartedSpace E S] [ChartedSpace E D] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  {Γ : Type*} [Group Γ] [MulAction Γ D]
  {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}
  [IsManifold 𝓘(ℝ,E) ∞ D]

variable (P Q : HeatPatch E F π f) (C : GeodesicallyComplete m) {g : D → Bil E}

/-- A linear correction in time leaves every spatial derivative at time t
unchanged. It solves the equation there exactly when its coefficient
equals the original defect. -/
private theorem correct_time {x : E} {t : ℝ}
    {v : E × ℝ → F} {c : E → Fin (Module.finrank ℝ E) → E}
    (hv : ContDiffAt ℝ ∞ v (x,t)) (B : E → F) :
    frameEquation C g f P.p P.y c (fun z => v z - (z.2 - t) • B z.1) x t ↔
      P.frameError C g c v x t = B x := by
  have hd : DifferentiableAt ℝ (fun s => v (x,s)) t :=
    (hv.differentiableAt (by simp)).comp t
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have ht : HasDerivAt (fun s : ℝ => v (x,s) - (s - t) • B x)
      (deriv (fun s => v (x,s)) t - B x) t := by
    simpa only [one_smul] using!
      hd.hasDerivAt.sub (((hasDerivAt_id' t).sub_const t).smul_const (B x))
  unfold frameEquation frameError
  simp only [sub_self, zero_smul, sub_zero]
  constructor
  · intro h
    rw [← sub_add_eq_sub_sub, ← ht.unique h]
    abel
  · intro h
    apply ht.congr_deriv
    rw [← h]
    abel

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space Y]

/-- Change the local equation by an isometry in each of the source
and target, using only a germ of agreement of the reconstructed maps. -/
private theorem change_equation (hn : NPC m) (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    {σ : D → D} (hσ : HeatIsometry g σ) {γ : Γ}
    {x y : E} {t : ℝ} {v w : E × ℝ → F} {c d : E → Fin (Module.finrank ℝ E) → E}
    (hx : x ∈ ball P.center (4 * P.r)) (hy : y ∈ ball Q.center (4 * Q.r))
    (hxy : σ (Q.lift y) = P.lift x)
    (hc : SpatialFrame (metricInChart g P.p) x (c x))
    (hd : SpatialFrame (metricInChart g Q.p) y (d y))
    (hv : ContDiffAt ℝ ∞ v (x,t)) (hw : ContDiffAt ℝ ∞ w (y,t))
    (he : ∀ᶠ z : E × ℝ in 𝓝 (y,t),
      let r := chartAt E P.p (σ (Q.lift z.1))
      heatCoordinates C f Q.p Q.y (z.1,w z) =
        L γ (heatCoordinates C f P.p P.y (r,v (r,z.2))))
    (h : frameEquation C g f P.p P.y c v x t) :
    frameEquation C g f Q.p Q.y d w y t := by
  let U := fun z : E × ℝ => heatCoordinates C f P.p P.y (z.1,v z)
  let V := fun z : E × ℝ => heatCoordinates C f Q.p Q.y (z.1,w z)
  let a := V (y,t)
  let T := chartAt F a ∘ L γ ∘ U
  let Λ := metricChristoffel (metricInChart m a)
  have hx' := ball_subset_closedBall hx
  have hy' := ball_subset_closedBall hy
  have hxt := P.inside hx'
  have hyt := Q.inside hy'
  have hσm : σ (Q.lift y) ∈ (chartAt E P.p).source := by
    rw [hxy]
    exact (chartAt E P.p).map_target hxt
  have hσx : chartAt E P.p (σ (Q.lift y)) = x := by
    rw [hxy]
    exact (chartAt E P.p).right_inv hxt
  have hUa : L γ (U (x,t)) ∈ (chartAt F a).source := by
    have e : a = L γ (U (chartAt E P.p (σ (Q.lift y)),t)) := he.self_of_nhds
    rw [hσx] at e
    rw [← e]
    exact mem_chart_source F a
  have hU : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ U (x,t) := by
    have h₁ := (heatCoordinates_regular C hn f H.smooth P.p P.y hxt
      (P.target _ hx') (v (x,t))).1
    have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E × F) ∞
        (fun z => (z.1,v z)) (x,t) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst.prodMk hv)
    have h₃ := h₁.comp (x,t) h₂
    exact h₃
  have hT : ContDiffAt ℝ ∞ T (x,t) := by
    have hch : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F a) (L γ (U (x,t))) :=
      contMDiffOn_chart.contMDiffAt ((chartAt F a).open_source.mem_nhds hUa)
    exact contMDiffAt_iff_contDiffAt.mp (hch.comp (x,t) (((H.action γ).smooth _).comp (x,t) hU))
  have hs : SpatialEquation (metricInChart g P.p) Λ T (x,t) := by
    refine SpatialEquation.target_isometry hm (H.action γ).smooth (H.action γ).metric
      hU hUa ⟨c x, hc, ?_⟩
    exact (heatFrameEquation_iff C g f P.p P.y hn hm H.smooth c hxt (P.target _ hx')
      hv (U (x,t)) (mem_chart_source F _)).mp h
  have hp := SpatialEquation.source_isometry_chart (x := Q.p) (y := P.p) (z := (y,t))
    hg hσ.smooth hσ.metric hyt hσm T Λ
    (by change ContDiffAt ℝ ∞ T (chartAt E P.p (σ (Q.lift y)),t); rwa [hσx])
    (by change SpatialEquation _ Λ T (chartAt E P.p (σ (Q.lift y)),t); rwa [hσx])
  apply (heatFrameEquation_iff C g f Q.p Q.y hn hm H.smooth d hyt (Q.target _ hy')
    hw a (mem_chart_source F _)).mpr
  exact spatialTrace_at hd hp (v' := chartAt F a ∘ V)
    (he.mono fun _ e => congrArg (chartAt F a) e.symm)

/-- The full semilinear error, without assuming the equation, is a
section of the pullback tangent bundle. The orthonormal frames on the
two patches can be chosen independently. -/
theorem frameError_change (hn : NPC m) (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    {x : E} {t : ℝ} {v w : E × ℝ → F} {c d : E → Fin (Module.finrank ℝ E) → E}
    (hx : x ∈ P.overlapSet Q)
    (hc : SpatialFrame (metricInChart g P.p) x (c x))
    (hd' : SpatialFrame (metricInChart g Q.p) (P.shift Q x) (d (P.shift Q x)))
    (hv : ContDiffAt ℝ ∞ v (x,t)) (hw : ContDiffAt ℝ ∞ w (P.shift Q x,t))
    (he : ∀ᶠ z : E × ℝ in 𝓝 (x,t), w (P.shift Q z.1,z.2) = P.transport Q L z.1 (v z)) :
    Q.frameError C g d w (P.shift Q x) t = P.transport Q L x (P.frameError C g c v x t) := by
  let : ContinuousConstSMul Γ D := ⟨fun γ => (hd γ).smooth.continuous⟩
  let y := P.shift Q x
  have hy : y ∈ Q.overlapSet P := P.shift_mem Q hx
  obtain ⟨δ,hδ,-⟩ := Q.overlap_local P H.proj H.invariant H.transitive hy
  let σ : D → D := fun d => δ • d
  let r : E → E := fun s => chartAt E P.p (σ (Q.lift s))
  have hxy : σ (Q.lift y) = P.lift x := by
    have heq : P.lift (Q.shift P (P.shift Q x)) = σ (Q.lift y) := hδ.self_of_nhds
    rwa [P.shift_left Q hx, eq_comm] at heq
  have hr : r y = x := by
    unfold r
    rw [hxy]
    exact (chartAt E P.p).right_inv (P.inside (ball_subset_closedBall hx.1))
  have hrSmooth : ContDiffAt ℝ ∞ r y := by
    have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ Q.lift y :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt E Q.p).open_target.mem_nhds (Q.inside (ball_subset_closedBall hy.1)))
    have h₂ : σ (Q.lift y) ∈ (chartAt E P.p).source :=
      hxy.symm ▸ (chartAt E P.p).map_target (P.inside (ball_subset_closedBall hx.1))
    have h₃ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E P.p) (σ (Q.lift y)) :=
      contMDiffOn_chart.contMDiffAt ((chartAt E P.p).open_source.mem_nhds h₂)
    exact contMDiffAt_iff_contDiffAt.mp (h₃.comp y (((hd δ).smooth _).comp y h₁))
  have hnear : ∀ᶠ s in 𝓝 y, r s ∈ P.overlapSet Q ∧ P.shift Q (r s) = s ∧
      Q.lift s = δ⁻¹ • P.lift (r s) := by
    filter_upwards [hδ, (Q.open_overlapSet P).mem_nhds hy] with s hs hdom
    have hdom' := Q.shift_mem P hdom
    have eq : r s = Q.shift P s := by
      change chartAt E P.p (δ • Q.lift s) = _
      rw [← hs]
      exact (chartAt E P.p).right_inv (P.inside (ball_subset_closedBall hdom'.1))
    rw [eq]
    exact ⟨hdom', Q.shift_left P hdom, by rw [hs, inv_smul_smul]⟩
  let a := P.frameError C g c v x t
  let B := fun s => P.transport Q L (r s) a
  let v₀ := fun z : E × ℝ => v z - (z.2 - t) • a
  let w₀ := fun z : E × ℝ => w z - (z.2 - t) • B z.1
  have hv₀ : ContDiffAt ℝ ∞ v₀ (x,t) :=
    hv.sub ((contDiffAt_snd.sub contDiffAt_const).smul contDiffAt_const)
  have hB : ContDiffAt ℝ ∞ B y := by
    have hT : ContDiffAt ℝ ∞ (P.transport Q L) (r y) := by
      rw [hr]
      exact transport_smooth H P Q hx
    exact (hT.comp y hrSmooth).clm_apply contDiffAt_const
  have hw₀ : ContDiffAt ℝ ∞ w₀ (y,t) :=
    hw.sub ((contDiffAt_snd.sub contDiffAt_const).smul (hB.comp (y,t) contDiffAt_fst))
  have eq₀ : frameEquation C g f P.p P.y c v₀ x t :=
    (correct_time P C (g := g) (c := c) hv (fun _ => a)).mpr rfl
  have eq₁ : frameEquation C g f Q.p Q.y d w₀ y t := by
    refine change_equation P Q C hn H hg hm (hd δ) (γ := δ⁻¹) hx.1 hy.1 hxy hc hd'
      hv₀ hw₀ ?_ eq₀
    have ht : Tendsto (fun z : E × ℝ => (r z.1,z.2)) (𝓝 (y,t)) (𝓝 (x,t)) := by
      have hf : ContinuousAt (@Prod.fst E ℝ) (y,t) := continuousAt_fst
      have hs : ContinuousAt (@Prod.snd E ℝ) (y,t) := continuousAt_snd
      have h₁ := ContinuousAt.comp (f := @Prod.fst E ℝ) (g := r) hrSmooth.continuousAt hf
      have h : ContinuousAt (fun z : E × ℝ => (r z.1,z.2)) (y,t) := h₁.prodMk hs
      simpa only [hr] using h.tendsto
    filter_upwards [ht.eventually he, continuousAt_fst.eventually hnear] with z hz hq
    obtain ⟨ho,hs,hl⟩ := hq
    have heq : w (P.shift Q (r z.1),z.2) = P.transport Q L (r z.1) (v (r z.1,z.2)) := hz
    rw [hs] at heq
    have hew : w₀ z = P.transport Q L (r z.1) (v₀ (r z.1,z.2)) := by
      simp only [w₀, v₀, B, map_sub, map_smul, ← heq, Prod.mk.eta]
    have hl' : Q.lift (P.shift Q (r z.1)) = δ⁻¹ • P.lift (r z.1) := by rwa [hs]
    have htr := transport_exp H P Q C hn ho hl' (v₀ (r z.1,z.2))
    rw [hs, ← hew] at htr
    exact htr
  have hfin : Q.frameError C g d w y t = B y :=
    (correct_time Q C (g := g) (c := d) hw B).mp eq₁
  unfold B at hfin
  rw [hr] at hfin
  exact hfin

end HeatPatch
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
