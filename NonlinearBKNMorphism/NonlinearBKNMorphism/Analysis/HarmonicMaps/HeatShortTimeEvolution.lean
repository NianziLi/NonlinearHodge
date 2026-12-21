import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRegularFrameSource
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRestartSmooth
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFramePotentialRegularity
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSpatialSourceEquation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSectionInitialValue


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

open scoped BoundedContinuousFunction
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,E) ∞ S]
  [MeasurableSpace E] [BorelSpace E] [T2Space Y]

namespace HeatCover.FrameSystem

variable {P : HeatCover E F π f} {g : D → Bil E}
  {e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
  (A : P.FrameSystem g e)

variable [SimplyConnectedSpace Y]
  (C : GeodesicallyComplete m) (hn : NPC m) (H : HeatDeck (E:=E) π f m L)
  (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
  (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))

include hn H hg hm hd in
/-- A translated smooth source gives a genuine geometric flow.
First derive the local equation using the spatial jets at fixed time.
Joint smoothness then follows from the semilinear equation. -/
theorem evolution_of_source {T : ℝ} (hT : 0 < T)
    {U₀ : D → Y} (he₀ : ∀ γ d, U₀ (γ • d) = L γ (U₀ d))
    {b : Fin P.count → E → F}
    (hb : P.Coherent L (fun i z => b i z.1) (Ioo 0 T))
    (hs : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      ContDiffAt ℝ ∞ (b i) x)
    (hb₀ : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      U₀ ((P.patch i).lift x) =
        heatCoordinates C f (P.patch i).p (P.patch i).y (x,b i x))
    {u : Fin P.count → (ℝ × E) →ᵇ F} (hu : A.SourceEquation L C T u b)
    (hr : ∀ i, SmoothBoundedFamily
      (fun z : E => fun p : ℝ × E => u i (max 0 (min T p.1),p.2+z))) :
    LocalEvolution π L g m U₀ T := by
  let w := A.potential T u
  let r := A.residual T u
  let source := fun (i : Fin P.count) (z : E × ℝ) => u i (z.2,z.1)
  have hw (i : Fin P.count) := A.potential_regular hT hr i
  have hj (i : Fin P.count) : SpatialJets (Ioo 0 T) univ 0
      (fun p : ℝ × E => w i (p.2,p.1)) := (hw i).1
  have hx (t : ℝ) (ht : t ∈ Ioo 0 T) (i : Fin P.count) (x : E) :
      ContDiffAt ℝ ∞ (fun z => w i (z,t)) x :=
    ((hj i 0).base.2 t ht).contDiffAt univ_mem
  obtain ⟨hv,hp⟩ := P.spatial_equation_of_local_sources L g A.frame b w source r
    C hn H hg hm hd isOpen_Ioo A.frame_ortho hb hs hx
    (fun t ht i x => (hw i).2.2.2 t ht x)
    (fun t _ i x _ => SourceEquation.apply A L C T u hu i x t)
  have hframe (i : Fin P.count) (k : Fin (Module.finrank ℝ E)) :
      ContDiff ℝ ∞ (fun z => A.frame i z k) :=
    contDiff_iff_contDiffAt.mpr fun x => A.frame_smooth i x k
  have hvs := P.restartedSection_smooth L g A.frame b w C hn H hg hm hd
    isOpen_Ioo hframe hs hj hp
  exact P.localEvolution_of_sections C hn H hg hm hd he₀ b
    (fun i x hh => (hs i x hh).continuousAt) hb₀ w
    (fun i => (hw i).2.1) (fun i => (hw i).2.2.1) hv hvs
    (fun i x t hy ht => ⟨A.frame i,A.frame_ortho i x hy,hp i x t hy ht⟩)


include A C hn H hg hm hd in
/-- Positive lifetime for a prescribed initial reference map. -/
theorem evolution_initial :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T, 0 < T → T ≤ ε → LocalEvolution π L g m f T := by
  let : ContinuousConstSMul Γ D := ⟨fun γ => (hd γ).smooth.continuous⟩
  let b : Fin P.count → E → F := 0
  have hb (i : Fin P.count) (x : E) (_ : x ∈ ball (P.patch i).center (2*(P.patch i).r)) :
      ContDiffAt ℝ ∞ (b i) x := contDiffAt_const
  have hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => A.frame i z k) x := fun i x _ => A.frame_smooth i x
  let N := P.incrementSource g A.frame C b
  have hN (i : Fin P.count) : Continuous (fun x => N i x 0) :=
    (P.increment_smooth g A.frame C H hn hg hm hc b hb i).continuous.comp
      (continuous_id.prodMk (continuous_const (y:=(0 : HeatJet E F))))
  choose B hB using fun i => (isCompact_closedBall (P.patch i).center (2*(P.patch i).r))
    |>.exists_bound_of_continuousOn (hN i).continuousOn
  obtain ⟨m₀,h₀⟩ := Finite.bddAbove_range B
  let M := max m₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hZ (i : Fin P.count) (x : E) : ‖N i x 0‖ ≤ M := by
    by_cases hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)
    · exact (hB i x (ball_subset_closedBall hx)).trans
        ((h₀ ⟨i,rfl⟩).trans (le_max_left _ _))
    · exact le_trans (le_of_eq (congrArg norm
        (P.incrementSource_support g A.frame C b i x hx 0))) (by rwa [norm_zero])
  have hmb : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      ‖b i x‖ ≤ M ∧ ‖fderiv ℝ (b i) x‖ ≤ M := by
    intro i x _
    change ‖(0:F)‖ ≤ M ∧ ‖fderiv ℝ (fun _ : E => (0:F)) x‖ ≤ M
    simpa only [(hasFDerivAt_const (0:F) x (𝕜:=ℝ)).fderiv,norm_zero] using And.intro hM hM
  obtain ⟨ε,hε,_,h⟩ := A.regular_background H hg C hn hm hM
  refine ⟨ε,hε,?_⟩
  intro T hT ht
  obtain ⟨u,hu,hr⟩ := h T hT ht b hb hmb hZ
  refine A.evolution_of_source C hn H hg hm hd hT H.equivariant ?_ hb ?_ hu hr
  · intro i j x t _ _ _ _ _ _
    exact (map_zero _).symm
  · intro i x _
    exact (expInFrame_zero C hn _ _).symm

include A C hn H hg hm hd in
/-- The continuation time is independent of the previous solution,
its slice time and the length of the previous time interval. -/
theorem evolution_restart (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (I : Set ℝ) (U : D × ℝ → Y) (a q : S × ℝ → ℝ), IsOpen I →
      MetricHeatFlowOn g m U (fun z => a (π z.1,z.2)) (fun z => q (π z.1,z.2)) I →
      (∀ γ d t, t ∈ I → U (γ • d,t) = L γ (U (d,t))) →
      ∀ s ∈ I, (∀ y, a (y,s) ≤ R ∧ q (y,s) ≤ R) →
      (∀ d, distance m (U (d,s)) (f d) ≤ R) →
      ∀ T, 0 < T → T ≤ ε → LocalEvolution π L g m (fun d => U (d,s)) T := by
  let : ContinuousConstSMul Γ D := ⟨fun γ => (hd γ).smooth.continuous⟩
  obtain ⟨M,hM,hB⟩ := P.restartCoordinates_bound C hn H hg hm R
  obtain ⟨ε,hε,_,h⟩ := A.regular_background H hg C hn hm hM
  refine ⟨ε,hε,?_⟩
  intro I U a q ho hu he s hs ha hD T hT ht
  let b := P.restartSlice C hn U s
  have hb (i : Fin P.count) (x : E) (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) :
      ContDiffAt ℝ ∞ (b i) x :=
    (P.restartCoordinates_smooth C hn H ho hu i x s hx hs).comp x
      (f:=fun y => (y,s)) (contDiffAt_id.prodMk contDiffAt_const)
  have hc : P.Coherent L (fun i z => b i z.1) (Ioo 0 T) := by
    intro i j x t _ _ _ hx hx' hy
    exact P.restartCoordinates_coherent C hn H he i j x s hs hx hx' hy
  have hbd (i : Fin P.count) (x : E) (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) :=
    hB I U a q ho hu s hs ha hD i x
      (ball_subset_closedBall (ball_subset_ball (by linarith [(P.patch i).hr]) hx))
  have hZ (i : Fin P.count) (x : E) : ‖P.incrementSource g A.frame C b i x 0‖ ≤ M := by
    by_cases hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)
    · unfold b
      rw [P.restartSource_zero g A.frame C hn H hg hm ho hu hs i hx (A.frame_ortho i x hx),
        norm_smul,Real.norm_of_nonneg (P.boundχ i _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (P.boundχ i _).2).trans (hbd i x hx).2.2
    · rwa [P.incrementSource_support g A.frame C b i x hx,norm_zero]
  obtain ⟨u,hu',hr⟩ := h T hT ht b hb
    (fun i x hx => ⟨(hbd i x hx).1,(hbd i x hx).2.1⟩) hZ
  refine A.evolution_of_source C hn H hg hm hd hT (fun γ d => he γ d s hs)
    hc hb ?_ hu' hr
  intro i x hx
  exact (P.restartCoordinates_exp C hn U i x s
    (ball_subset_ball (by linarith [(P.patch i).hr]) hx)).symm

end HeatCover.FrameSystem

/-- A common existence time for the initial reference map and all
equivariant heat-flow slices with the stated bounds. -/
theorem localEvolution_exists [CompactSpace S] [T2Space S] [SimplyConnectedSpace Y]
    {g : D → Bil E} (hπ : SheetCharts E π) (hs : Function.Surjective π)
    (C : GeodesicallyComplete m) (hn : NPC m) (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d)) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ T, 0 < T → T ≤ ε → LocalEvolution π L g m f T) ∧
    ∀ (I : Set ℝ) (U : D × ℝ → Y) (a q : S × ℝ → ℝ), IsOpen I →
    MetricHeatFlowOn g m U (fun z => a (π z.1,z.2)) (fun z => q (π z.1,z.2)) I →
    (∀ γ d t, t ∈ I → U (γ • d,t) = L γ (U (d,t))) →
    ∀ s ∈ I, (∀ y, a (y,s) ≤ R ∧ q (y,s) ≤ R) →
    (∀ d, distance m (U (d,s)) (f d) ≤ R) →
    ∀ T, 0 < T → T ≤ ε → LocalEvolution π L g m (fun d => U (d,s)) T := by
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨P,⟨A⟩⟩ := compactHeatLocalization (F:=F) hπ hs H.smooth.continuous hg e
  obtain ⟨t,ht,h₀⟩ := A.evolution_initial C hn H hg hm hd
  obtain ⟨s,hs,h₁⟩ := A.evolution_restart C hn H hg hm hd R
  exact ⟨min t s,lt_min ht hs,fun T hT hε => h₀ T hT (hε.trans (min_le_left _ _)),
    fun I U a q ho hu he τ hτ ha hD T hT hε =>
      h₁ I U a q ho hu he τ hτ ha hD T hT (hε.trans (min_le_right _ _))⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
