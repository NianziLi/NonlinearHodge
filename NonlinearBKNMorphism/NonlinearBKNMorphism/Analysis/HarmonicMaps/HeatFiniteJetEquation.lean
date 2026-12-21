import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetLocalization
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoefficientEquation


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

variable (w u r : Fin P.count → E × ℝ → F)

omit [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,E) ∞ S] in
private lemma supported_shift {i j : Fin P.count} {x : E}
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r))
    (h : (P.patch i).base.symm x ∈ tsupport (P.ψ j)) :
    x ∈ (P.patch i).overlapSet (P.patch j) ∧
    (P.patch i).shift (P.patch j) x ∈ ball (P.patch j).center (2*(P.patch j).r) := by
  have ht := P.outer j h
  exact ⟨⟨hx,(P.patch j).regionMono (by linarith [(P.patch j).hr]) ht⟩,ht.2⟩

omit [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,E) ∞ S] in
private lemma weight_zero_off {i j : Fin P.count} {x : E}
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r))
    (h : (P.patch i).base.symm x ∉ tsupport (P.ψ j)) :
    P.weight L i j =ᶠ[𝓝 x] 0 := by
  let A := P.patch i
  have ht := (A.projects x (ball_subset_closedBall hx)).1
  filter_upwards [(A.base.symm.continuousAt ht)
    ((isClosed_tsupport (P.ψ j)).isOpen_compl.mem_nhds h)] with z hz
  have hn : P.ψ j (A.base.symm z) = 0 := by
    by_contra hne
    exact hz (subset_tsupport _ hne)
  by_cases hs : z ∈ (P.patch i).overlapSet (P.patch j)
  · rw [P.weight_of_mem L hs,show P.ψ j ((P.patch i).base.symm z) = 0 from hn,zero_smul]
    rfl
  · exact P.weight_zero L hs

private lemma off_equation {T : E → F →L[ℝ] F} {x : E}
    (hT : T =ᶠ[𝓝 x] 0) (φ : E → E) (b : E → Bil E)
    (d : E → Fin (Module.finrank ℝ E) → E) (k : E × ℝ → F) (s a : F) (t : ℝ) :
    let W := fun z : E × ℝ => T z.1 (k (φ z.1,z.2))
    let J := coefficientJet b d T φ x (k (φ x,t),fderiv ℝ (fun y => k (y,t)) (φ x),a)
    ContDiffAt ℝ 2 (fun y => W (y,t)) x ∧
    W (x,t) = J.1 ∧ fderiv ℝ (fun y => W (y,t)) x = J.2.1 ∧
      HasDerivAt (fun τ => W (x,τ)) (metricLaplacian b (fun y => W (y,t)) x (d x) +
        T x s + J.2.2) t := by
  intro W J
  have hW : (fun y => W (y,t)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hT] with y hy
    change T y = 0 at hy
    exact congrArg (fun U : F →L[ℝ] F => U (k (φ y,t))) hy
  have h₁ : fderiv ℝ (fun y => W (y,t)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hW.fderiv (𝕜:=ℝ)] with y hy
    exact hy.trans (hasFDerivAt_const _ _).fderiv
  have h₂ : fderiv ℝ (fderiv ℝ (fun y => W (y,t))) x = 0 :=
    h₁.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv
  have hj : J = 0 := by unfold J; rw [coefficientJet_zero _ _ _ hT,zero_apply]
  rw [hj]
  refine ⟨contDiffAt_const.congr_of_eventuallyEq hW,hW.self_of_nhds,h₁.self_of_nhds,?_⟩
  have hz : T x = 0 := hT.self_of_nhds
  have hL : metricLaplacian b (fun y => W (y,t)) x (d x) = 0 := by
    have hf : fderiv ℝ (fun y => W (y,t)) x = 0 := h₁.self_of_nhds
    simp only [metricLaplacian,hf,h₂,zero_apply,Finset.sum_const_zero,add_zero]
  rw [hL,hz]
  simp only [W,hz,zero_apply,Prod.snd_zero,add_zero]
  exact hasDerivAt_const _ _

variable (H : HeatDeck (E:=E) π f m L)
  (hg : IsSmoothRiemannianMetric E g)
  (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
  (hc : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
    SpatialFrame (metricInChart g (P.patch i).p) x (c i x))
  {t : ℝ}
  (hw : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
    ContDiffAt ℝ 2 (fun y => w i (y,t)) x)
  (ht : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
    HasDerivAt (fun s => w i (x,s))
      (metricLaplacian (metricInChart g (P.patch i).p) (fun y => w i (y,t)) x (c i x)
        + u i (x,t) + r i (x,t)) t)

include H hg hd hc hw ht in
private lemma term_equation {i : Fin P.count} (j : Fin P.count) {x : E}
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) :
    let φ := (P.patch i).shift (P.patch j)
    let W := fun z : E × ℝ => P.weight L i j z.1 (w j (φ z.1,z.2))
    let b := P.jetBlock L g c i j x (w j (φ x,t),fderiv ℝ (fun z => w j (z,t)) (φ x),r j (φ x,t))
    ContDiffAt ℝ 2 (fun y => W (y,t)) x ∧
    W (x,t) = b.1 ∧ fderiv ℝ (fun z => W (z,t)) x = b.2.1 ∧
      HasDerivAt (fun s => W (x,s))
        (metricLaplacian (metricInChart g (P.patch i).p) (fun z => W (z,t)) x (c i x) +
          P.weight L i j x (u j (φ x,t)) + b.2.2) t := by
  let : ContinuousConstSMul Γ D := ⟨fun γ => (hd γ).smooth.continuous⟩
  have hx' : x ∈ ball (P.patch i).center (4*(P.patch i).r) :=
    ball_subset_ball (by linarith [(P.patch i).hr]) hx
  by_cases h : (P.patch i).base.symm x ∈ tsupport (P.ψ j)
  · obtain ⟨hm,hy⟩ := P.supported_shift hx' h
    have hy' : (P.patch i).shift (P.patch j) x ∈ ball (P.patch j).center (4*(P.patch j).r) :=
      ball_subset_ball (by linarith [(P.patch j).hr]) hy
    have hφ := (P.patch i).shift_smooth (P.patch j) hm
    have hT := P.weight_smooth H j hx'
    refine ⟨(hT.of_le (by simp)).clm_apply
      ((hw j _ hy).comp (f := (P.patch i).shift (P.patch j)) x (hφ.of_le (by simp))),?_⟩
    exact coefficientEquation (w:=w j) (c:=c i) (d:=c j)
      (P.metricPatch_smooth g hg hx').1 (P.metricPatch_smooth g hg hy').1 hT hφ
      (HeatPatch.shift_isometry_nhds H hd _ _ hm) (hc i x hx) (hc j _ hy)
      (hw j _ hy) (ht j _ hy)
  · exact off_equation (P.weight_zero_off L hx' h) _ _ (c i) (w j) _ _ t

include H hg hd hc hw ht in
/-- Formula for the assembled potential. The differentiated weights
and frozen-kernel errors enter only through the last jet component. -/
theorem rebuild_equation {i : Fin P.count} {x : E}
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) :
    let V := P.localSum L w
    let b := P.rebuildJet L g c w r i x t
    V i (x,t) = b.1 ∧ fderiv ℝ (fun z => V i (z,t)) x = b.2.1 ∧
      HasDerivAt (fun s => V i (x,s))
        (metricLaplacian (metricInChart g (P.patch i).p) (fun z => V i (z,t)) x (c i x)
          + P.localSum L u i (x,t) + b.2.2) t := by
  intro V b
  let W := fun (j : Fin P.count) (z : E × ℝ) =>
    P.weight L i j z.1 (w j ((P.patch i).shift (P.patch j) z.1,z.2))
  let J := fun j => P.jetBlock L g c i j x
    (w j ((P.patch i).shift (P.patch j) x,t),
      fderiv ℝ (fun z => w j (z,t)) ((P.patch i).shift (P.patch j) x),
      r j ((P.patch i).shift (P.patch j) x,t))
  have h (j : Fin P.count) := P.term_equation L g c w u r H hg hd hc hw ht j hx
  have hf : ∀ j, ContDiffAt ℝ 2 (fun z => W j (z,t)) x := fun j => (h j).1
  have hb : b = ∑ j, J j := rfl
  rw [hb]
  refine ⟨?_,?_,?_⟩
  · change ∑ j, W j (x,t) = _
    rw [Prod.fst_sum]
    exact Finset.sum_congr rfl fun j _ => (h j).2.1
  · change fderiv ℝ (fun z => ∑ j, W j (z,t)) x = _
    rw [Prod.snd_sum,Prod.fst_sum,fderiv_fintype_sum hf]
    exact Finset.sum_congr rfl fun j _ => (h j).2.2.1
  · let G := metricInChart g (P.patch i).p
    let U := fun j => P.weight L i j x (u j ((P.patch i).shift (P.patch j) x,t))
    change HasDerivAt (fun s => ∑ j, W j (x,s))
      (metricLaplacian G (fun z => ∑ j, W j (z,t)) x (c i x) +
        (∑ j, U j) + (∑ j, J j).2.2) t
    rw [metricLaplacian_sum _ _ hf,Prod.snd_sum,Prod.snd_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun j _ => (h j).2.2.2

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
