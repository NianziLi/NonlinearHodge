import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSourceInput
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoupledRegularity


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

variable [ContinuousConstSMul Γ D] (H : HeatDeck (E:=E) π f m L)
  (hg : IsSmoothRiemannianMetric E g)

omit [T2Space Y] in
include H hg in
/-- Uniform lifetime on which the finite system admits a source smooth
under spatial translations. -/
theorem regular_source {M l : ℝ} (hM : 0 ≤ M) (hl : 0 ≤ l) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧
      ∀ T, 0 < T → T ≤ T₀ → ∀ N : Fin P.count → E → HeatJet E F → F,
      (∀ i, ContDiff ℝ ∞ (Function.uncurry (N i))) →
      (∀ i x, ‖N i x 0‖ ≤ M) →
      (∀ i x y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖N i x y - N i x z‖ ≤ l * ‖y-z‖) →
      (∀ i x, x ∉ ball (P.patch i).center (2*(P.patch i).r) → ∀ z, N i x z = 0) →
      ∃ u : Fin P.count → (ℝ × E) →ᵇ F,
        CoupledSourceEquation e A.A A.b (P.jetBlock L g A.frame)
          (fun i j => (P.patch i).shift (P.patch j)) N T u ∧
        ∀ i, SmoothBoundedFamily
          (fun z : E => fun p : ℝ × E => u i (max 0 (min T p.1),p.2+z)) := by
  obtain ⟨T₀,K,h₀,h₁,_,h⟩ := A.source H hg hM hl
  choose η hη using fun i => existsJetCutoff (P.patch i).center (P.patch i).hr
  have hB := P.jetBlock_cutoff_smooth L g A.frame H hg
    (fun i x _ => A.frame_smooth i x) η hη
  obtain ⟨T₁,hT₁,_,hreg⟩ := coupledRegularityUniform e A.A A.b (L:=fun _ => A.L)
    (fun _ => A.one) (fun i => (A.coeff i).frame.size)
    (fun i x => ((A.coeff i).frame.inverse x).val)
    (fun i => (A.coeff i).frame.lip) (fun i x => ((A.coeff i).bound x).val)
    (fun i => (A.coeff i).frame.smooth) (fun i => (A.coeff i).frame.smoothInv)
    (fun i => (A.coeff i).frame.smoothJac) (fun i => (A.coeff i).frame.eventual)
    (fun i => (A.coeff i).smooth) (fun i => (A.coeff i).eventual)
    (fun i => (P.patch i).center) (fun i => (P.patch i).r) (fun i => (P.patch i).hr)
    (fun i j x => η i x • P.jetBlock L g A.frame i j x)
    (fun i j => (P.patch i).shift (P.patch j))
    (fun i j => (hB i j).1) (fun i j => (hB i j).2)
    (P.shift_smooth_cutoff L g A.frame η hη) one_pos hM hl
  refine ⟨min T₀ T₁,lt_min h₀ hT₁,(min_le_left _ _).trans h₁,?_⟩
  intro T hT ht N hN hZ hL hS
  obtain ⟨u,hu,he,-⟩ := h T hT (ht.trans (min_le_left _ _)) N
    (fun i => (hN i).continuous) hZ hL hS
  refine ⟨u,he,hreg T hT (ht.trans (min_le_right _ _)) N hN hZ hL hS u hu.le ?_⟩
  intro i t x
  rw [he i t x]
  by_cases hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)
  · simp only [(hη i).2.1 x hx,one_smul]
  · rw [hS i x hx,hS i x hx]

variable (C : GeodesicallyComplete m) (hn : NPC m)
  (hm : IsSmoothRiemannianMetric F m)

include H hg hn hm in
theorem regular_background {M : ℝ} (hM : 0 ≤ M) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧
    ∀ T, 0 < T → T ≤ T₀ → ∀ b : Fin P.count → E → F,
      (∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
        ContDiffAt ℝ ∞ (b i) x) →
      (∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
        ‖b i x‖ ≤ M ∧ ‖fderiv ℝ (b i) x‖ ≤ M) →
      (∀ i x, ‖P.incrementSource g A.frame C b i x 0‖ ≤ M) →
      ∃ u : Fin P.count → (ℝ × E) →ᵇ F, A.SourceEquation L C T u b ∧
        ∀ i, SmoothBoundedFamily
          (fun z : E => fun p : ℝ × E => u i (max 0 (min T p.1),p.2+z)) := by
  have hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => A.frame i z k) x := fun i x _ => A.frame_smooth i x
  obtain ⟨l,hl,hL⟩ := P.increment_lipschitz g A.frame C H hn hg hm hc hM
  obtain ⟨T₀,h₀,h₁,h⟩ := A.regular_source H hg hM hl
  refine ⟨T₀,h₀,h₁,?_⟩
  intro T hT ht b hb hmb hZ
  exact h T hT ht _ (P.increment_smooth g A.frame C H hn hg hm hc b hb)
    hZ (hL b hmb) (P.incrementSource_support g A.frame C b)

end HeatCover.FrameSystem

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
