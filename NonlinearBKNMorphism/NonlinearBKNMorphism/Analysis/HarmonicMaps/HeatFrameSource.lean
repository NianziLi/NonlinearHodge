import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRestartSource
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactHeatLocalization
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoupledVolterraSolution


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

/-- The orthonormal frame in the inner part of each full-space chart. -/
def frame (i : Fin P.count) (x : E) (k : Fin (Module.finrank ℝ E)) : E :=
  A.A i x (e k)

omit [IsManifold 𝓘(ℝ,F) ∞ Y] [IsManifold 𝓘(ℝ,E) ∞ S] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [T2Space Y] [FiniteDimensional ℝ E] in
lemma frame_smooth (i : Fin P.count) (x : E) (k : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞ (fun y => A.frame i y k) x :=
  (A.coeff i).frame.smooth.contDiffAt.clm_apply contDiffAt_const

omit [IsManifold 𝓘(ℝ,F) ∞ Y] [IsManifold 𝓘(ℝ,E) ∞ S] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [T2Space Y] [FiniteDimensional ℝ E] in
lemma frame_ortho (i : Fin P.count) (x : E)
    (hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)) :
    SpatialFrame (metricInChart g (P.patch i).p) x (A.frame i x) :=
  (A.coeff i).ortho x (ball_subset_closedBall
    (ball_subset_ball (by linarith [(P.patch i).hr]) hx))

/-- A full-space solution of the coupled Volterra source equations
with jet estimates. The frozen kernels use the actual frame extensions
and their smooth drift. -/
def HasSource (L : Γ → Y → Y) (N : Fin P.count → E → HeatJet E F → F)
    (T M K : ℝ) : Prop :=
  ∃ u : Fin P.count → (ℝ × E) →ᵇ F, ‖u‖ < M ∧
    CoupledSourceEquation e A.A A.b (P.jetBlock L g A.frame)
      (fun i j => (P.patch i).shift (P.patch j)) N T u ∧
    (∀ v : Fin P.count → (ℝ × E) →ᵇ F, ‖v‖ ≤ M →
      CoupledSourceEquation e A.A A.b (P.jetBlock L g A.frame)
        (fun i j => (P.patch i).shift (P.patch j)) N T v → v = u) ∧
    ∀ i, Continuous (frozenJet e (A.A i) (A.b i) T (u i)) ∧
      (∀ t x, x ∉ ball (P.patch i).center (2*(P.patch i).r) → u i (t,x) = 0) ∧
      ∀ p : ℝ × E, let J := frozenJet e (A.A i) (A.b i) T (u i)
        ‖J p‖ ≤ K * Real.sqrt T * ‖u‖ ∧ ‖(J p).1‖ ≤ K*T*‖u‖ ∧
        HasFDerivAt (fun x => (J (p.1,x)).1) (J p).2.1 p.2

variable [ContinuousConstSMul Γ D] (H : HeatDeck (E:=E) π f m L)
  (hg : IsSmoothRiemannianMetric E g)

omit [T2Space Y] in
include H hg in
/-- Uniform existence of the analytic source system for fixed chart
coefficients and fixed C⁰ and Lipschitz bounds on the reaction. -/
theorem source {M l : ℝ} (hM : 0 ≤ M) (hl : 0 ≤ l) :
    ∃ T₀ K : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ 0 ≤ K ∧
      ∀ T, 0 < T → T ≤ T₀ → ∀ N : Fin P.count → E → HeatJet E F → F,
      (∀ i, Continuous (Function.uncurry (N i))) →
      (∀ i x, ‖N i x 0‖ ≤ M) →
      (∀ i x y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖N i x y - N i x z‖ ≤ l * ‖y-z‖) →
      (∀ i x, x ∉ ball (P.patch i).center (2*(P.patch i).r) → ∀ z, N i x z = 0) →
      A.HasSource L N T (2*M+1) K := by
  exact coupledVolterraUniform e A.A A.b (L:=fun _ => A.L) (fun _ => A.one)
    (fun i => (A.coeff i).frame.size) (fun i x => ((A.coeff i).frame.inverse x).val)
    (fun i => (A.coeff i).frame.lip) (fun i x => ((A.coeff i).bound x).val)
    (fun i => (A.coeff i).smooth.continuous)
    (fun i => (P.patch i).center) (fun i => (P.patch i).r) (fun i => (P.patch i).hr)
    (P.jetBlock L g A.frame) (fun i j => (P.patch i).shift (P.patch j))
    (P.jetBlock_smooth L g A.frame H hg (fun i x _ => A.frame_smooth i x))
    (P.shift_continuous L g A.frame) one_pos hM hl

variable (C : GeodesicallyComplete m) (hn : NPC m) (hm : IsSmoothRiemannianMetric F m)

include H hg hn hm in
/-- The same time and norm bounds work for all smooth backgrounds
with bounded value and spatial derivative and bounded zero-input
reaction. No common bound on second spatial derivatives is required. -/
theorem source_background {M : ℝ} (hM : 0 ≤ M) :
    ∃ T₀ K : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ 0 ≤ K ∧
    ∀ T, 0 < T → T ≤ T₀ → ∀ b : Fin P.count → E → F,
      (∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
        ContDiffAt ℝ ∞ (b i) x) →
      (∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
        ‖b i x‖ ≤ M ∧ ‖fderiv ℝ (b i) x‖ ≤ M) →
      (∀ i x, ‖P.incrementSource g A.frame C b i x 0‖ ≤ M) →
      A.HasSource L (P.incrementSource g A.frame C b) T (2*M+1) K := by
  have hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => A.frame i z k) x := fun i x _ => A.frame_smooth i x
  obtain ⟨l,hl,hL⟩ := P.increment_lipschitz g A.frame C H hn hg hm hc hM
  obtain ⟨T₀,K,h₀,h₁,hK,h⟩ := A.source H hg hM hl
  refine ⟨T₀,K,h₀,h₁,hK,?_⟩
  intro T hT ht b hb hmb hZ
  exact h T hT ht _ (fun i => (P.increment_smooth g A.frame C H hn hg hm hc b hb i).continuous)
    hZ (hL b hmb) (P.incrementSource_support g A.frame C b)

include H hg hn hm in
/-- Starting at the fixed reference map requires the zero section. -/
theorem source_initial :
    ∃ T₀ M K : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ 0 < M ∧ 0 ≤ K ∧
      ∀ T, 0 < T → T ≤ T₀ →
        A.HasSource L (P.incrementSource g A.frame C 0) T M K := by
  have hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => A.frame i z k) x := fun i x _ => A.frame_smooth i x
  let N := P.incrementSource g A.frame C 0
  have hN (i : Fin P.count) : Continuous (fun x => N i x 0) :=
    (P.increment_smooth g A.frame C H hn hg hm hc 0
      (fun _ _ _ => contDiffAt_const) i).continuous.comp
      (continuous_id.prodMk (continuous_const (y:= (0 : HeatJet E F))))
  choose B hB using fun i => (isCompact_closedBall (P.patch i).center (2*(P.patch i).r))
    |>.exists_bound_of_continuousOn (hN i).continuousOn
  obtain ⟨m₀,h₀⟩ := Finite.bddAbove_range B
  let M := max m₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨T₀,K,ht,ht',hk,hs⟩ := A.source_background H hg C hn hm hM
  refine ⟨T₀,2*M+1,K,ht,ht',by positivity,hk,?_⟩
  intro T hT ht
  refine hs T hT ht 0 (fun _ _ _ => contDiffAt_const) ?_ ?_
  · intro i x _
    change ‖(0:F)‖ ≤ M ∧ ‖fderiv ℝ (fun _ : E => (0:F)) x‖ ≤ M
    simpa only [(hasFDerivAt_const (0:F) x (𝕜:=ℝ)).fderiv,norm_zero] using And.intro hM hM
  · intro i x
    by_cases hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)
    · exact (hB i x (ball_subset_closedBall hx)).trans
        ((h₀ ⟨i,rfl⟩).trans (le_max_left _ _))
    · rwa [P.incrementSource_support g A.frame C 0 i x hx,norm_zero]

include H hg hn hm in
/-- The old equation turns bounds on the value, first derivative and
velocity into uniform short-time existence for the new source system. -/
theorem source_restart [SimplyConnectedSpace Y] {M : ℝ} (hM : 0 ≤ M) :
    ∃ T₀ K : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ 0 ≤ K ∧
      ∀ T, 0 < T → T ≤ T₀ →
      ∀ (I : Set ℝ) (U : D × ℝ → Y) (a q : D × ℝ → ℝ),
      IsOpen I → MetricHeatFlowOn g m U a q I → ∀ s ∈ I,
      (∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
        let v := P.restartCoordinates C hn U i
        ‖v (x,s)‖ ≤ M ∧ ‖fderiv ℝ (fun y => v (y,s)) x‖ ≤ M ∧
        ‖deriv (fun t => v (x,t)) s‖ ≤ M) →
      A.HasSource L (P.incrementSource g A.frame C (P.restartSlice C hn U s)) T (2*M+1) K := by
  obtain ⟨l,hl,hL⟩ := P.restartSource_bounds g A.frame C hn H hg hm
    (fun i x _ => A.frame_smooth i x) A.frame_ortho hM
  obtain ⟨T₀,K,h₀,h₁,hK,h⟩ := A.source H hg hM hl
  refine ⟨T₀,K,h₀,h₁,hK,?_⟩
  intro T hT ht I U a q ho hu s hs hb
  obtain ⟨hN,hZ,hB,hS⟩ := hL I U a q ho hu s hs hb
  exact h T hT ht _ (fun i => (hN i).continuous) hZ hB hS

end HeatCover.FrameSystem

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
