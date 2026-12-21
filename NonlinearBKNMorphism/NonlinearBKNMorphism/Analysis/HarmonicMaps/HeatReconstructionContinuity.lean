import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSectionFlow
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalizedWeights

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
    {Γ : Type*} [Group Γ] [MulAction Γ D] {π : D → S} {f : D → Y}
    {m : Y → Bil F} {L : Γ → Y → Y}

namespace HeatCover

variable (P : HeatCover E F π f)

/-- Local sums are continuous at the time boundary when the individual
potentials are continuous. The change of coordinates is only used on
the overlap, since the weight vanishes locally off the overlap. -/
theorem localSum_continuous [ContinuousConstSMul Γ D] [IsManifold 𝓘(ℝ,E) ∞ D]
    [IsManifold 𝓘(ℝ,E) ∞ S] (H : HeatDeck (E := E) π f m L)
    {w : Fin P.count → E × ℝ → F} {i : Fin P.count} {x : E} {t : ℝ}
    (hx : x ∈ ball (P.patch i).center (2 * (P.patch i).r))
    (hw : ∀ j, Continuous (w j)) :
    ContinuousAt (P.localSum L w i) (x,t) := by
  let A := P.patch i
  have hx' : x ∈ ball A.center (4 * A.r) :=
    ball_subset_ball (show 2 * A.r ≤ 4 * A.r by linarith only [A.hr]) hx
  unfold localSum
  apply tendsto_finsetSum
  intro j _
  let B := P.patch j
  change ContinuousAt (fun p : E × ℝ => P.weight L i j p.1 (w j (A.shift B p.1,p.2))) (x,t)
  by_cases h : x ∈ A.overlapSet B
  · have hf : ContinuousAt (fun p : E × ℝ => (A.shift B p.1,p.2)) (x,t) :=
      ((A.shift_smooth B h).continuousAt.comp (f := Prod.fst) (g := A.shift B) (x := (x,t)) continuousAt_fst).prodMk
        continuousAt_snd
    exact ((P.weight_smooth H j hx').continuousAt.comp (f := Prod.fst) (x := (x,t)) continuousAt_fst).clm_apply
      ((hw j).continuousAt.comp (x := (x,t)) hf)
  · have hz := P.weight_zero_near (i := i) (j := j) L hx' h
    apply (continuousAt_const (y := (0 : F))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := (x,t))).eventually hz] with p hp
    change P.weight L i j p.1 = 0 at hp
    rw [hp]
    rfl

variable [IsManifold 𝓘(ℝ,E) ∞ D] [FiniteDimensional ℝ F] [T2Space Y]

/-- Continuity of a reconstruction up to the initial time. The same
local coordinates represent the initial map and the positive-time
map, including on all translates of the chosen lifts. -/
theorem reconstruction_continuous (C : GeodesicallyComplete m) (hn : NPC m)
    (H : HeatDeck (E := E) π f m L)
    (hd : ∀ γ : Γ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun d : D => γ • d))
    {T : ℝ} {u₀ : D → Y} {U : D × ℝ → Y} {v : Fin P.count → E × ℝ → F}
    (he₀ : ∀ (γ : Γ) d, u₀ (γ • d) = L γ (u₀ d))
    (he : ∀ (γ : Γ) d t, t ∈ Ioo 0 T → U (γ • d,t) = L γ (U (d,t)))
    (hv : ∀ i, ContinuousOn (v i)
      (ball (P.patch i).center (2 * (P.patch i).r) ×ˢ Ico 0 T))
    (hr₀ : ∀ i x, x ∈ ball (P.patch i).center (2 * (P.patch i).r) →
      u₀ ((P.patch i).lift x) =
        heatCoordinates C f (P.patch i).p (P.patch i).y (x,v i (x,0)))
    (hr : ∀ i x t, x ∈ ball (P.patch i).center (2 * (P.patch i).r) → t ∈ Ioo 0 T →
      U ((P.patch i).lift x,t) =
        heatCoordinates C f (P.patch i).p (P.patch i).y (x,v i (x,t))) :
    ContinuousOn (fun z : D × ℝ => if z.2 = 0 then u₀ z.1 else U z)
      (univ ×ˢ Ico 0 T) := by
  let V := fun z : D × ℝ => if z.2 = 0 then u₀ z.1 else U z
  rintro ⟨d,t⟩ ⟨-,ht⟩
  obtain ⟨i,hi⟩ := P.doubled_cover (π d)
  let A := P.patch i
  let x := A.base (π d)
  have hx : x ∈ ball A.center (2 * A.r) := hi.2
  have hx4 : x ∈ closedBall A.center (4 * A.r) :=
    ball_subset_closedBall (ball_subset_ball
      (show 2 * A.r ≤ 4 * A.r by linarith only [A.hr]) hx)
  have hs : π d ∈ A.region (4 * A.r) :=
    A.regionMono (show 2 * A.r ≤ 4 * A.r by linarith only [A.hr]) hi
  obtain ⟨γ,hγ,-⟩ := H.transitive (A.lift x) d (A.sheet hs).symm
  let a := chartAt E A.p
  have hxt := A.inside hx4
  have hy : γ⁻¹ • d = a.symm x :=
    (congrArg (fun b : D => γ⁻¹ • b) hγ.symm).trans (inv_smul_smul γ (A.lift x))
  have hm : γ⁻¹ • d ∈ a.source := hy.symm ▸ a.map_target hxt
  let r := fun p : D × ℝ => γ⁻¹ • p.1
  let b := fun p : D × ℝ => (a (r p),p.2)
  have hb : b (d,t) = (x,t) := by
    change (a (γ⁻¹ • d),t) = (x,t)
    rw [hy,a.right_inv hxt]
  have hrc : ContinuousAt r (d,t) := (hd γ⁻¹ _).continuousAt.comp continuousAt_fst
  have hbc : ContinuousAt b (d,t) :=
    ((a.continuousAt hm).comp (x := (d,t)) (f := r) hrc).prodMk continuousAt_snd
  let D₀ : Set (D × ℝ) := univ ×ˢ Ico 0 T
  let B : Set (E × ℝ) := ball A.center (2 * A.r) ×ˢ Ico 0 T
  have hnear : ∀ᶠ p in 𝓝[D₀] (d,t), b p ∈ B := by
    have h₁ : (b (d,t)).1 ∈ ball A.center (2 * A.r) := by rw [hb]; exact hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hbc.fst (isOpen_ball.mem_nhds h₁))] with p hp hp'
    exact ⟨hp',hp.2⟩
  have hbt : Tendsto b (𝓝[D₀] (d,t)) (𝓝[B] (x,t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hnear⟩
    rw [← hb]
    exact hbc.continuousWithinAt
  let F₀ := fun z : E × ℝ => heatCoordinates C f A.p A.y (z.1,v i z)
  have hF : ContinuousWithinAt F₀ B (x,t) := by
    have hco := (heatCoordinates_regular C hn f H.smooth A.p A.y hxt
      (A.target _ hx4) (v i (x,t))).1.continuousAt
    have hj : ContinuousWithinAt (fun z : E × ℝ => (z.1,v i z)) B (x,t) :=
      continuousAt_fst.continuousWithinAt.prodMk (hv i _ ⟨hx,ht⟩)
    exact hco.comp_continuousWithinAt (x := (x,t)) (g := heatCoordinates C f A.p A.y)
      (f := fun z : E × ℝ => (z.1,v i z)) hj
  have hc : ContinuousWithinAt (fun p => L γ (F₀ (b p))) D₀ (d,t) := by
    change Tendsto (fun p => L γ (F₀ (b p))) (𝓝[D₀] (d,t)) (𝓝 (L γ (F₀ (b (d,t)))))
    rw [hb]
    exact ((H.action γ).smooth _).continuousAt.tendsto.comp (hF.tendsto.comp hbt)
  have eq : V =ᶠ[𝓝[D₀] (d,t)] fun p => L γ (F₀ (b p)) := by
    filter_upwards [hnear, mem_nhdsWithin_of_mem_nhds
      (hrc (a.open_source.mem_nhds hm))] with p hp hp'
    have hs' : A.lift (b p).1 = r p := a.left_inv hp'
    have hg : γ • A.lift (b p).1 = p.1 := by rw [hs']; exact smul_inv_smul γ p.1
    have ht' : p.2 ∈ Ico 0 T := hp.2
    change (if p.2 = 0 then u₀ p.1 else U p) =
      L γ (heatCoordinates C f A.p A.y ((b p).1,v i ((b p).1,p.2)))
    by_cases hzero : p.2 = 0
    · rw [ite_eq_left hzero,hzero,← hr₀ i _ hp.1,← he₀, hg]
    · have hpos : p.2 ∈ Ioo 0 T := ⟨lt_of_le_of_ne ht'.1 (Ne.symm hzero),ht'.2⟩
      rw [ite_eq_right hzero,← hr i _ _ hp.1 hpos,← he γ _ _ hpos,hg]
  exact hc.congr_of_eventuallyEq eq (eq.eq_of_nhdsWithin ⟨mem_univ _,ht⟩)

end HeatCover
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
