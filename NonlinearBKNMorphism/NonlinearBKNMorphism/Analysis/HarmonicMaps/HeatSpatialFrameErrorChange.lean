import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameErrorChange

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace HeatPatch

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  [ChartedSpace E S] [ChartedSpace E D] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  {Γ : Type*} [Group Γ] [MulAction Γ D]
  {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}
  [IsManifold 𝓘(ℝ,E) ∞ D]
  (P Q : HeatPatch E F π f) (C : GeodesicallyComplete m) {g : D → Bil E}

private theorem affine_time {v : E × ℝ → F} {x : E} {t : ℝ} (B : E → F)
    (h : HasDerivAt (fun s => v (x,s)) (B x) t)
    (c : E → Fin (Module.finrank ℝ E) → E) :
    P.frameError C g c (fun z => v (z.1,t) + (z.2 - t) • B z.1) x t =
      P.frameError C g c v x t := by
  have he : HasDerivAt (fun s : ℝ => v (x,t) + (s - t) • B x) (B x) t := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' t).sub_const t).smul_const (B x)).const_add (v (x,t))
  unfold frameError
  simp only [he.deriv,h.deriv,sub_self,zero_smul,add_zero]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space Y]
    [IsManifold 𝓘(ℝ,E) ∞ S]

/-- Covariance at a fixed time requires only smooth spatial slices and
a time derivative in the first chart. Local compatibility determines
the other time derivative, even without mixed differentiability. -/
theorem frameError_change_spatial (hn : NPC m) (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    {x : E} {t : ℝ} {v w : E × ℝ → F} {c d : E → Fin (Module.finrank ℝ E) → E}
    (hx : x ∈ P.overlapSet Q)
    (hc : SpatialFrame (metricInChart g P.p) x (c x))
    (hd' : SpatialFrame (metricInChart g Q.p) (P.shift Q x) (d (P.shift Q x)))
    (hv : ContDiffAt ℝ ∞ (fun z => v (z,t)) x)
    (hw : ContDiffAt ℝ ∞ (fun z => w (z,t)) (P.shift Q x))
    (hv' : DifferentiableAt ℝ (fun s => v (x,s)) t)
    (he : ∀ᶠ z : E × ℝ in 𝓝 (x,t), w (P.shift Q z.1,z.2) = P.transport Q L z.1 (v z)) :
    Q.frameError C g d w (P.shift Q x) t = P.transport Q L x (P.frameError C g c v x t) := by
  let : ContinuousConstSMul Γ D := ⟨fun γ => (hd γ).smooth.continuous⟩
  let y := P.shift Q x
  let a := deriv (fun s => v (x,s)) t
  let B : E → F := fun z => P.transport Q L (Q.shift P z) a
  let v₀ := fun z : E × ℝ => v (z.1,t) + (z.2 - t) • a
  let w₀ := fun z : E × ℝ => w (z.1,t) + (z.2 - t) • B z.1
  have hB : ContDiffAt ℝ ∞ B y := by
    have hT : ContDiffAt ℝ ∞ (P.transport Q L) (Q.shift P y) := by
      rw [show Q.shift P y = x from P.shift_left Q hx]
      exact transport_smooth H P Q hx
    exact (hT.comp y (Q.shift_smooth P (P.shift_mem Q hx))).clm_apply contDiffAt_const
  have hv₀ : ContDiffAt ℝ ∞ v₀ (x,t) :=
    (hv.comp (x,t) contDiffAt_fst).add
      ((contDiffAt_snd.sub contDiffAt_const).smul contDiffAt_const)
  have hw₀ : ContDiffAt ℝ ∞ w₀ (y,t) :=
    (hw.comp (y,t) contDiffAt_fst).add
      ((contDiffAt_snd.sub contDiffAt_const).smul (hB.comp (y,t) contDiffAt_fst))
  have hw' : HasDerivAt (fun s => w (y,s)) (B y) t := by
    have he' : (fun s => w (y,s)) =ᶠ[𝓝 t] (P.transport Q L x) ∘ (fun s => v (x,s)) := by
      have h : ContinuousAt (fun s => (x,s)) t := continuousAt_const.prodMk continuousAt_id
      exact h.eventually he
    have ha : B y = P.transport Q L x a := by
      unfold B y
      rw [P.shift_left Q hx]
    rw [ha]
    exact ((P.transport Q L x).hasFDerivAt.comp_hasDerivAt t hv'.hasDerivAt).congr_of_eventuallyEq he'
  have he₀ : ∀ᶠ z : E × ℝ in 𝓝 (x,t),
      w₀ (P.shift Q z.1,z.2) = P.transport Q L z.1 (v₀ z) := by
    have h : ContinuousAt (@Prod.fst E ℝ) (x,t) := continuousAt_fst
    have h' : ContinuousAt (fun z : E × ℝ => (z.1,t)) (x,t) := h.prodMk continuousAt_const
    filter_upwards [h.eventually ((P.open_overlapSet Q).eventually_mem hx), h'.eventually he]
      with z hz e
    change w (P.shift Q z.1,t) = P.transport Q L z.1 (v (z.1,t)) at e
    simp only [w₀,v₀,B,P.shift_left Q hz,map_add,map_smul,e]
  have hfull := frameError_change P Q C hn H hg hm hd hx hc hd' hv₀ hw₀ he₀
  exact (affine_time Q C (g := g) B hw' d).symm.trans
    (hfull.trans (congrArg (P.transport Q L x)
      (affine_time P C (g := g) (fun _ => a) hv'.hasDerivAt c)))

end HeatPatch
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
