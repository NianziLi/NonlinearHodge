import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSpatialPullback
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalSourceSystem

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
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  {Γ : Type*} [Group Γ] [MulAction Γ D]
  {π : D → S} {f : D → Y} {m : Y → Bil F} {I : Set ℝ}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,E) ∞ S]

namespace HeatCover
variable (P : HeatCover E F π f)
  (L : Γ → Y → Y) (g : D → Bil E)
  (c : Fin P.count → E → Fin (Module.finrank ℝ E) → E)
  (b : Fin P.count → E → F) (w : Fin P.count → E × ℝ → F)

omit [FiniteDimensional ℝ F] in
/-- Local spatial regularity of the reconstructed section. A summand
away from its overlap vanishes on an open neighborhood. -/
theorem restartedSection_spatialJets (H : HeatDeck (E:=E) π f m L)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d)) (ho : IsOpen I)
    (hb : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      ContDiffAt ℝ ∞ (b i) x)
    (hw : ∀ i, SpatialJets I univ 0 (fun p : ℝ × E => w i (p.2,p.1)))
    (i : Fin P.count) :
    SpatialJets I (ball (P.patch i).center (2*(P.patch i).r)) 0
      (fun p => P.restartedSection L b w i (p.2,p.1)) := by
  let : ContinuousConstSMul Γ D := ⟨fun γ => (hd γ).smooth.continuous⟩
  let A := P.patch i
  let U := ball A.center (2*A.r)
  have hU : IsOpen U := isOpen_ball
  have hfull : U ⊆ ball A.center (4*A.r) := ball_subset_ball (by linarith [A.hr])
  have hb' : ContDiffOn ℝ ∞ (b i) U := fun x hx => (hb i x hx).contDiffWithinAt
  have h₀ : SpatialJets I U 0 (fun p => b i p.2) :=
    fun _ => spatialOrder_static hU hb'
  refine h₀.add (spatialJets_sum Finset.univ (fun j p =>
    P.weight L i j p.2 (w j (A.shift (P.patch j) p.2,p.1))) hU ?_) hU
  intro j _ k
  let B := P.patch j
  apply spatialOrder_local ho
  intro x hx
  by_cases h : x ∈ A.overlapSet B
  · let V := U ∩ A.overlapSet B
    have hV : IsOpen V := hU.inter (A.open_overlapSet B)
    have hφ : ContDiffOn ℝ ∞ (A.shift B) V := fun _ hz =>
      (A.shift_smooth B hz.2).contDiffWithinAt
    have hweight : ContDiffOn ℝ ∞ (P.weight L i j) V := fun _ hz =>
      (P.weight_smooth H j (hfull hz.1)).contDiffWithinAt
    have h₁ : SpatialOrder I V 0 k (fun p => P.weight L i j p.2) :=
      spatialOrder_static hV hweight
    have h₂ := (hw j).pullback hV hφ k
    exact ⟨V,hV,⟨hx,h⟩,(h₁.prodMk h₂ hV).comp hV isOpen_univ
      (N:=fun z : (F →L[ℝ] F) × F => z.1 z.2)
      (contDiff_fst.clm_apply contDiff_snd).contDiffOn (mapsTo_univ _ _)⟩
  obtain ⟨V,hz,hV,hx'⟩ := _root_.mem_nhds_iff.mp (P.weight_zero_near (i:=i) (j:=j) L (hfull hx) h)
  refine ⟨V,hV,hx', (spatialOrder_static (I:=I) (n:=0) (k:=k)
    (f:=fun _ => (0:F)) hV contDiffOn_const).congr hV ?_⟩
  intro p hp
  have hw0 : P.weight L i j p.2 = 0 := hz hp.2
  change P.weight L i j p.2 (w j (A.shift (P.patch j) p.2,p.1)) = 0
  rw [hw0]
  rfl

/-- The reconstructed local solution is jointly smooth wherever it
satisfies the frame equation. The separate potentials need only have
continuous spatial derivatives of every order. -/
theorem restartedSection_smooth [T2Space Y]
    (C : GeodesicallyComplete m) (hn : NPC m) (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (ho : IsOpen I)
    (hc : ∀ i k, ContDiff ℝ ∞ (fun x => c i x k))
    (hb : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      ContDiffAt ℝ ∞ (b i) x)
    (hw : ∀ i, SpatialJets I univ 0 (fun p : ℝ × E => w i (p.2,p.1)))
    (he : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
      frameEquation C g f (P.patch i).p (P.patch i).y (c i)
        (P.restartedSection L b w i) x t) :
    ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
      ContDiffAt ℝ ∞ (P.restartedSection L b w i) (x,t) := by
  intro i x t hx ht
  let A := P.patch i
  let U := ball A.center (2*A.r)
  let v := fun p : ℝ × E => P.restartedSection L b w i (p.2,p.1)
  have hs : SpatialJets I U 0 v := P.restartedSection_spatialJets L g b w H hd ho hb hw i
  let V : Set (SpatialJetSpace E F) := Prod.fst ⁻¹' U
  have hV : IsOpen V := isOpen_ball.preimage continuous_fst
  let R : E × F × (E →L[ℝ] F) → F := fun z =>
    frameReaction C g f A.p A.y (c i) z.1 z.2.1 z.2.2
  let N : SpatialJetSpace E F → F := fun z =>
    (∑ k, z.2.2.2 (c i z.1 k) (c i z.1 k)) + R (z.1,z.2.1,z.2.2.1)
  have hN : ContDiffOn ℝ ∞ N V := by
    intro z hz
    have hu : z.1 ∈ closedBall A.center (4*A.r) :=
      ball_subset_closedBall (ball_subset_ball (by linarith [A.hr])
        (show z.1 ∈ U from hz))
    have hR : ContDiffAt ℝ ∞ R (z.1,z.2.1,z.2.2.1) :=
      frameReaction_smooth C g f A.p A.y hn hm hg H.smooth (A.inside hu) (A.target _ hu)
        (fun k => (hc i k).contDiffAt) _ _
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.add
    · apply ContDiffAt.sum
      intro k _
      have hk : ContDiffAt ℝ ∞ (fun z : SpatialJetSpace E F => c i z.1 k) z :=
        (hc i k).contDiffAt.comp z contDiffAt_fst
      exact (contDiffAt_snd.snd.snd.clm_apply hk).clm_apply hk
    · exact hR.comp z (contDiffAt_fst.prodMk
        (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.fst))
  have hdiff := smoothEvolution ho (show IsOpen U from isOpen_ball) hs hV hN
    (fun _ hp => hp.2) (fun s hs y hy => he i y s hy hs)
  have hat := hdiff.contDiffAt ((ho.prod isOpen_ball).mem_nhds
    (show (t,x) ∈ I ×ˢ U from ⟨ht,hx⟩))
  exact hat.comp (x,t) (contDiffAt_snd.prodMk contDiffAt_fst)

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
