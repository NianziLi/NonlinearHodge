import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPatchTransport
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameEquation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSourceChange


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

namespace HeatCover
variable (P : HeatCover E F π f)
  {I : Set ℝ} {v : Fin P.count → E × ℝ → F}

/-- Compatibility of the local vectors on the doubled balls. -/
def Coherent (L : Γ → Y → Y) (v : Fin P.count → E × ℝ → F) (I : Set ℝ) : Prop :=
  ∀ (i j : Fin P.count) (x : E) (t : ℝ), t ∈ I →
    let A := P.patch i
    let B := P.patch j
    x ∈ A.overlapSet B →
    x ∈ ball A.center (2*A.r) →
    A.shift B x ∈ ball B.center (2*B.r) →
    v j (A.shift B x,t) = A.transport B L x (v i (x,t))

variable [FiniteDimensional ℝ F] [T2Space Y]
  (C : GeodesicallyComplete m) (hn : NPC m)
  (H : HeatDeck (E:=E) π f m L)

private def value (v : Fin P.count → E × ℝ → F) (i : Fin P.count) (z : E × ℝ) : Y :=
  heatCoordinates C f (P.patch i).p (P.patch i).y (z.1,v i z)

private def Reads (v : Fin P.count → E × ℝ → F) (L : Γ → Y → Y)
    (d : D) (t : ℝ) (u : Y) : Prop :=
  ∀ (i : Fin P.count) (γ : Γ),
    π d ∈ (P.patch i).region (2*(P.patch i).r) →
    d = γ • (P.patch i).lift ((P.patch i).base (π d)) →
    u = L γ (P.value C v i ((P.patch i).base (π d),t))

omit [FiniteDimensional ℝ F] [T2Space Y] [IsManifold 𝓘(ℝ,F) ∞ Y] in
lemma doubled_cover (s : S) : ∃ i, s ∈ (P.patch i).region (2*(P.patch i).r) := by
  by_contra! h
  have he (i : Fin P.count) : P.χ i s = 0 := by
    by_contra hn
    exact h i ((P.patch i).regionMono (by linarith [(P.patch i).hr])
      (P.inner i (subset_tsupport (P.χ i) hn)))
  have hh := P.sum s
  simp [he] at hh

omit [FiniteDimensional ℝ F] [T2Space Y] [IsManifold 𝓘(ℝ,F) ∞ Y] in
private lemma full {A : HeatPatch E F π f} {s : S} (h : s ∈ A.region (2*A.r)) :
    s ∈ A.region (4*A.r) := A.regionMono (by linarith [A.hr]) h

omit [FiniteDimensional ℝ F] [T2Space Y] [IsManifold 𝓘(ℝ,F) ∞ Y] in
include H in
private lemma sheetThrough (d : D) :
    ∃ (i : Fin P.count) (γ : Γ), π d ∈ (P.patch i).region (2*(P.patch i).r) ∧
      d = γ • (P.patch i).lift ((P.patch i).base (π d)) := by
  obtain ⟨i,hi⟩ := P.doubled_cover (π d)
  obtain ⟨γ,hγ,-⟩ := H.transitive _ d ((P.patch i).sheet (full hi)).symm
  exact ⟨i,γ,hi,hγ.symm⟩

include H hn in
private lemma commonValue (hv : P.Coherent L v I) (d : D) (t : ℝ) (ht : t ∈ I) :
    ∃ u, P.Reads C v L d t u := by
  obtain ⟨i,γ,hi,he⟩ := P.sheetThrough H d
  let A := P.patch i
  refine ⟨L γ (P.value C v i (A.base (π d),t)),?_⟩
  intro j δ hj hd
  let B := P.patch j
  let x := A.base (π d)
  have hs : A.shift B x = B.base (π d) := by
    unfold x HeatPatch.shift
    rw [A.base.left_inv hi.1]
  have hx : x ∈ A.overlapSet B := A.overlap_mem B (full hi) (full hj)
  have hu : A.shift B x ∈ ball B.center (2*B.r) := hs.symm ▸ hj.2
  have hv' := hv i j x t ht hx hi.2 hu
  have hδ : B.lift (A.shift B x) = (δ⁻¹*γ) • A.lift x := by
    rw [hs,mul_smul,← show d = γ • A.lift x from he,hd,inv_smul_smul,H.invariant,(P.patch j).sheet (full hj)]
  have e := HeatPatch.transport_exp H A B C hn hx hδ (v i (x,t))
  change L γ (P.value C v i (x,t)) = L δ (P.value C v j (B.base (π d),t))
  rw [← hs]
  unfold value
  dsimp only
  rw [hv',e,← H.mul,mul_inv_cancel_left]

include H hn in
lemma glue (hv : P.Coherent L v I) :
    ∃ u : D × ℝ → Y,
      (∀ (i : Fin P.count) (x : E) (t : ℝ),
        x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
        u ((P.patch i).lift x,t) = heatCoordinates C f (P.patch i).p (P.patch i).y
          (x,v i (x,t))) ∧
      (∀ (γ : Γ) (d : D) (t : ℝ), t ∈ I → u (γ • d,t) = L γ (u (d,t))) := by
  classical
  have he (z : D × ℝ) : ∃ y, z.2 ∈ I → P.Reads C v L z.1 z.2 y := by
    by_cases ht : z.2 ∈ I
    · obtain ⟨y,hy⟩ := P.commonValue C hn H hv z.1 z.2 ht
      exact ⟨y,fun _ => hy⟩
    · exact ⟨f z.1,fun h => False.elim (ht h)⟩
  choose u hu using he
  refine ⟨u,?_,?_⟩
  · intro i x t hx ht
    let A := P.patch i
    have h2 : 2*A.r ≤ 4*A.r := by linarith [A.hr]
    have h3 : x ∈ closedBall A.center (4*A.r) :=
      ball_subset_closedBall (ball_subset_ball h2 hx)
    have hp : π (A.lift x) = A.base.symm x := (A.projects x h3).2
    have hs : A.base (π (A.lift x)) = x := by rw [hp,A.base.right_inv (A.projects x h3).1]
    have hr : π (A.lift x) ∈ A.region (2*A.r) := hp.symm ▸ A.base_mem h2 hx
    have h := hu (A.lift x,t) ht i 1 hr (by rw [one_smul,show
      (P.patch i).base (π (A.lift x)) = x from hs])
    change u (A.lift x,t) = L 1 (P.value C v i (A.base (π (A.lift x)),t)) at h
    rw [hs,H.unit] at h
    exact h
  · intro γ d t ht
    obtain ⟨i,δ,hi,hd⟩ := P.sheetThrough H d
    have hi' : π (γ • d) ∈ (P.patch i).region (2*(P.patch i).r) := by
      rwa [H.invariant]
    have hd' : γ • d = (γ * δ) • (P.patch i).lift ((P.patch i).base (π (γ • d))) := by
      rw [H.invariant,mul_smul,← hd]
    have h := hu (γ • d,t) ht i (γ*δ) hi' hd'
    have k := hu (d,t) ht i δ hi hd
    dsimp only at h k
    rw [h,k,H.mul,H.invariant]

variable [IsManifold 𝓘(ℝ,E) ∞ D]

omit [FiniteDimensional ℝ F] [T2Space Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [IsManifold 𝓘(ℝ,E) ∞ D] in
private lemma insideFull (A : HeatPatch E F π f) {x : E}
    (hx : x ∈ ball A.center (2*A.r)) : x ∈ closedBall A.center (4*A.r) :=
  ball_subset_closedBall (ball_subset_ball (by linarith [A.hr]) hx)

include H hn in
private lemma smoothGlue (ho : IsOpen I)
    (hd : ∀ γ : Γ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun d : D => γ • d))
    (hv : ∀ (i : Fin P.count) (x : E) (t : ℝ),
      x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I → ContDiffAt ℝ ∞ (v i) (x,t))
    {u : D × ℝ → Y}
    (hu : ∀ (i : Fin P.count) (x : E) (t : ℝ),
      x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
      u ((P.patch i).lift x,t) = heatCoordinates C f (P.patch i).p (P.patch i).y (x,v i (x,t)))
    (he : ∀ (γ : Γ) (d : D) (t : ℝ), t ∈ I → u (γ • d,t) = L γ (u (d,t))) :
    ContMDiffOn (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I) := by
  rintro ⟨d,t⟩ ⟨-,ht⟩
  obtain ⟨i,γ,hi,heq⟩ := P.sheetThrough H d
  let A := P.patch i
  let x := A.base (π d)
  have hx : x ∈ ball A.center (2*A.r) := hi.2
  have hx4 := insideFull A hx
  have hxt := A.inside hx4
  let a := chartAt E A.p
  have hy : γ⁻¹ • d = a.symm x := by
    calc
      γ⁻¹ • d = γ⁻¹ • (γ • A.lift x) := congrArg (fun b : D => γ⁻¹ • b) heq
      _ = _ := inv_smul_smul _ _
  have hm : γ⁻¹ • d ∈ a.source := hy.symm ▸ a.map_target hxt
  let r := fun p : D × ℝ => γ⁻¹ • p.1
  let b := fun p : D × ℝ => (a (r p),p.2)
  have hb : b (d,t) = (x,t) := by
    change (a (γ⁻¹ • d),t) = (x,t)
    rw [hy,a.right_inv hxt]
  have hr : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) ∞ r (d,t) :=
    (hd γ⁻¹ _).comp (d,t) contMDiffAt_fst
  have ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ a (r (d,t)) :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds hm)
  have hb' : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E × ℝ) ∞ b (d,t) :=
    (ha.comp _ hr).prodMk_space contMDiffAt_snd
  have hs : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ (P.value C v i) (b (d,t)) := by
    rw [hb]
    have hc := (heatCoordinates_regular C hn f H.smooth A.p A.y hxt
      (A.target _ hx4) (v i (x,t))).1
    have hv' : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E × F) ∞
        (fun z => (z.1,v i z)) (x,t) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst.prodMk (hv i x t hx ht))
    exact hc.comp (x,t) hv'
  apply ContMDiffAt.contMDiffWithinAt
  apply (((H.action γ).smooth _).comp (d,t) (hs.comp _ hb')).congr_of_eventuallyEq
  have hb'' : b (d,t) ∈ ball A.center (2*A.r) ×ˢ I := hb.symm ▸ ⟨hx,ht⟩
  filter_upwards [hr.continuousAt (a.open_source.mem_nhds hm),
    hb'.continuousAt ((isOpen_ball.prod ho).mem_nhds hb'')] with p h1 h2
  have h3 : A.lift (b p).1 = r p := a.left_inv h1
  change u p = L γ (P.value C v i (b p))
  have h4 : u (A.lift (b p).1,p.2) = P.value C v i (b p) :=
    hu i _ _ h2.1 h2.2
  rw [← h4,h3,← he γ (r p) p.2 h2.2]
  simp only [r,smul_inv_smul,Prod.mk.eta]

omit [FiniteDimensional ℝ F] in
private lemma congrSpatial {G : E → Bil E} {Λ : F → F →L[ℝ] F →L[ℝ] F}
    {a b : E × ℝ → F} {z : E × ℝ} (he : a =ᶠ[𝓝 z] b)
    (ha : SpatialEquation G Λ a z) : SpatialEquation G Λ b z := by
  obtain ⟨c,hc,heq⟩ := ha
  have hd : fderiv ℝ a =ᶠ[𝓝 z] fderiv ℝ b := he.fderiv
  refine ⟨c,hc,?_⟩
  simpa only [covHess,he.eq_of_nhds,hd.eq_of_nhds,hd.fderiv_eq (𝕜:=ℝ)] using heq

include H hn in
/-- Reconstruct a smooth equivariant map from compatible local
semilinear solutions. Its lifted equation holds in the actual charts
of the finite cover, with the specified domain and target metrics. -/
theorem reconstruct (g : D → Bil E) (hh : IsSmoothRiemannianMetric F m)
    (ho : IsOpen I)
    (hd : ∀ γ : Γ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun d : D => γ • d))
    (hv : P.Coherent L v I)
    (hs : ∀ (i : Fin P.count) (x : E) (t : ℝ),
      x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I → ContDiffAt ℝ ∞ (v i) (x,t))
    (hp : ∀ (i : Fin P.count) (x : E) (t : ℝ),
      x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
      ∃ c : E → Fin (Module.finrank ℝ E) → E,
        SpatialFrame (metricInChart g (P.patch i).p) x (c x) ∧
        frameEquation C g f (P.patch i).p (P.patch i).y c (v i) x t) :
    ∃ u : D × ℝ → Y,
      ContMDiffOn (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I) ∧
      (∀ (γ : Γ) (d : D) (t : ℝ), t ∈ I → u (γ • d,t) = L γ (u (d,t))) ∧
      (∀ (i : Fin P.count) (x : E) (t : ℝ),
        x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
        u ((P.patch i).lift x,t) = heatCoordinates C f (P.patch i).p (P.patch i).y
          (x,v i (x,t))) ∧
      (∀ (i : Fin P.count) (z : E × ℝ),
        z.1 ∈ ball (P.patch i).center (2*(P.patch i).r) → z.2 ∈ I →
        let w := fun a : E × ℝ => u ((P.patch i).lift a.1,a.2)
        SpatialEquation (metricInChart g (P.patch i).p)
          (metricChristoffel (metricInChart m (w z))) (chartAt F (w z) ∘ w) z) := by
  obtain ⟨u,hu,he⟩ := P.glue C hn H hv
  refine ⟨u,P.smoothGlue C hn H ho hd hs hu he,he,hu,?_⟩
  rintro i ⟨x,t⟩ hx ht w
  let A := P.patch i
  let a := w (x,t)
  obtain ⟨c,hc,hv⟩ := hp i x t hx ht
  have hy : heatCoordinates C f A.p A.y (x,v i (x,t)) ∈ (chartAt F a).source := by
    rw [show heatCoordinates C f A.p A.y (x,v i (x,t)) = a from (hu i x t hx ht).symm]
    exact mem_chart_source F _
  have hx4 := insideFull A hx
  have h := (heatFrameEquation_iff C g f A.p A.y hn hh H.smooth c
    (A.inside hx4) (A.target _ hx4) (hs i x t hx ht) a hy).mp hv
  have heq : (chartAt F a ∘ P.value C v i) =ᶠ[𝓝 (x,t)] chartAt F a ∘ w := by
    filter_upwards [(isOpen_ball.prod ho).mem_nhds
      (show (x,t) ∈ ball A.center (2*A.r) ×ˢ I from ⟨hx,ht⟩)] with p hp
    exact congrArg (chartAt F a) (hu i p.1 p.2 hp.1 hp.2).symm
  exact congrSpatial heq ⟨c x,hc,h⟩
end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
