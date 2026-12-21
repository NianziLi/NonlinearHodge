import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetLocalization
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetCutoff

/-!
# Support of the localized heat coefficients

The multiplying cutoff confines a block to its own chart. Off the
overlap the transport weight vanishes on a neighbourhood. Its first
and second derivatives vanish there as well, so the support of the
whole block stays within the overlap where the shift is smooth.
-/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open CompactRealFormMetricDescent Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,E) ∞ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {Γ : Type*} [Group Γ] [MulAction Γ D]
    {π : D → S} {f : D → Y} {m : Y → Bil F}

namespace HeatCover

variable (P : HeatCover E F π f) (L : Γ → Y → Y) (g : D → Bil E)
    (c : Fin P.count → E → Fin (Module.finrank ℝ E) → E)

/-- The closed support is contained in the actual overlap of the two
patches. Only the support condition on the scalar cutoff is needed. -/
lemma jetBlock_cutoff_overlap (i j : Fin P.count) {η : E → ℝ}
    (hs : tsupport η ⊆ ball (P.patch i).center (3*(P.patch i).r)) :
    tsupport (fun y => η y • P.jetBlock L g c i j y) ⊆
      (P.patch i).overlapSet (P.patch j) := by
  intro x hx
  have hsub : tsupport (fun y => η y • P.jetBlock L g c i j y) ⊆ tsupport η := by
    refine closure_mono ?_
    intro y hy
    change η y ≠ 0
    intro he
    exact hy (by simp only [he,zero_smul])
  have hx' : x ∈ ball (P.patch i).center (4*(P.patch i).r) :=
    ball_subset_ball (by linarith [(P.patch i).hr]) (hs (hsub hx))
  by_contra h
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [(P.weight_zero_near L hx' h).eventuallyEq_nhds] with y hy
  have hz : P.jetBlock L g c i j y = 0 := coefficientJet_zero _ _ _ hy
  change η y • P.jetBlock L g c i j y = 0
  rw [hz,smul_zero]

variable [IsManifold 𝓘(ℝ,E) ∞ S]

/-- Smoothness of the base shift at every point of the support,
including limit points where the block itself vanishes. -/
theorem shift_smooth_cutoff (η : Fin P.count → E → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i) ∧
      (∀ x ∈ ball (P.patch i).center (2*(P.patch i).r), η i x = 1) ∧
      tsupport (η i) ⊆ ball (P.patch i).center (3*(P.patch i).r) ∧
      ∀ x, 0 ≤ η i x ∧ η i x ≤ 1)
    (i j : Fin P.count) (x : E) (hx : x ∈ tsupport (fun y => η i y • P.jetBlock L g c i j y)) :
    ContDiffAt ℝ ∞ ((P.patch i).shift (P.patch j)) x :=
  (P.patch i).shift_smooth (P.patch j) (P.jetBlock_cutoff_overlap L g c i j (hη i).2.2.1 hx)

/-- The cutoffs from the heat jet reconstruction extend each local
coefficient block smoothly with compact support to the whole space. -/
theorem jetBlock_cutoff_smooth [IsManifold 𝓘(ℝ,F) ∞ Y] [ContinuousConstSMul Γ D]
    (H : HeatDeck (E:=E) π f m L) (hg : IsSmoothRiemannianMetric E g)
    (hc : ∀ i x, x ∈ ball (P.patch i).center (3*(P.patch i).r) →
      ∀ k, ContDiffAt ℝ ∞ (fun z => c i z k) x)
    (η : Fin P.count → E → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i) ∧
      (∀ x ∈ ball (P.patch i).center (2*(P.patch i).r), η i x = 1) ∧
      tsupport (η i) ⊆ ball (P.patch i).center (3*(P.patch i).r) ∧
      ∀ x, 0 ≤ η i x ∧ η i x ≤ 1)
    (i j : Fin P.count) :
    ContDiff ℝ ∞ (fun y => η i y • P.jetBlock L g c i j y) ∧
    HasCompactSupport (fun y => η i y • P.jetBlock L g c i j y) :=
  jetCutoff_smooth (P.patch i).center (P.patch i).hr (hη i).1 (hη i).2.2.1
    (P.jetBlock_smooth L g c H hg hc i j)

end HeatCover
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
