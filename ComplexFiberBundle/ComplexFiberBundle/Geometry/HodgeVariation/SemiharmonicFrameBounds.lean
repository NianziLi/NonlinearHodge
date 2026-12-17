import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicFrameTransition

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift

namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J}

theorem transition_cost_continuous (J : AdjointFrames j L)
    {k i : ι} {z : ℂ} (hk : z ∈ (j.e k).target) (hi : (j.e k).symm z ∈ (j.e i).source) :
    ContinuousAt (transition_cost J k i) z := by
  let t := (j.e k).symm.trans (j.e i)
  have ht : AnalyticAt ℂ (fun w => j.e i ((j.e k).symm w)) z := by
    have hd : DifferentiableOn ℂ (fun w => j.e i ((j.e k).symm w)) t.source := by
      intro w hw
      have h := j.compatible k i ((j.e k).symm w) ((j.e k).map_target hw.1) hw.2
      rw [(j.e k).right_inv hw.1] at h
      exact h.differentiableWithinAt
    exact hd.analyticAt (t.open_source.mem_nhds ⟨hk,hi⟩)
  have hg : ContinuousAt (fun w => adjoint_size (J.g k i ((j.e k).symm w))) z := by
    unfold ContinuousAt adjoint_size
    apply tendsto_finsetSum
    intro l _
    apply tendsto_finsetSum
    intro r _
    have h := J.hol k i ((j.e k).symm z) ((j.e k).map_target hk) hi
      ((Module.finBasis ℂ L) r) ((Module.finBasis ℂ L).coord l)
    rw [(j.e k).right_inv hk] at h
    exact h.continuousAt.norm
  exact continuousAt_const.add (ht.deriv.continuousAt.norm.mul hg)

variable (P : HiggsData J) {α : Type*} (i : α → ι) (W : α → Set ℂ)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))

include hc in
theorem local_bound (k : ι) (z : ℂ) (hz : z ∈ (j.e k).target) :
    ∃ B : ℝ, ∀ᶠ w in 𝓝 z, ∀ s : semiharmonicTriples P,
      (∀ a, ∀ u ∈ W a, unit_coeffs s (i a) u 1) → unit_coeffs s k w B := by
  obtain ⟨a,ha,hw⟩ := hc ((j.e k).symm z)
  have ht := transition_cost_continuous J hz ha
  have hs := (j.e k).symm.continuousAt hz
  have h : ContinuousAt (fun w => j.e (i a) ((j.e k).symm w)) z :=
    ((j.e (i a)).continuousAt ha).comp hs
  refine ⟨transition_cost J k (i a) z + 1, ?_⟩
  filter_upwards [(j.e k).open_target.eventually_mem hz,
    hs.eventually ((j.e (i a)).open_source.eventually_mem ha),
    h.eventually (mem_interior_iff_mem_nhds.mp hw),
    ht.eventually (gt_mem_nhds (lt_add_one _))] with w hkw hiw hu hb
  intro s H
  have e := transition_unit ((j.e k).map_target hkw) hiw (H a _ hu)
  rw [(j.e k).right_inv hkw] at e
  exact e.mono hb.le

include hc in
/-- Control on the covering patches gives simultaneous bounds on any compact
part of any chart, including closed disks larger than the covering disks. -/
theorem compact_bound (k : ι) (D : Set ℂ) (hD : IsCompact D) (hk : D ⊆ (j.e k).target) :
    ∃ B : ℝ, ∀ s : semiharmonicTriples P,
      (∀ a, ∀ z ∈ W a, unit_coeffs s (i a) z 1) → ∀ z ∈ D, unit_coeffs s k z B := by
  refine hD.induction_on (p := fun T => ∃ B : ℝ, ∀ s : semiharmonicTriples P,
    (∀ a, ∀ z ∈ W a, unit_coeffs s (i a) z 1) → ∀ z ∈ T, unit_coeffs s k z B)
    ⟨0,fun _ _ _ h => h.elim⟩ ?_ ?_ ?_
  · rintro S T h ⟨B,hB⟩
    exact ⟨B,fun s hs z hz => hB s hs z (h hz)⟩
  · rintro S T ⟨B,hB⟩ ⟨C,hC⟩
    refine ⟨max B C,fun s hs z hz => ?_⟩
    rcases hz with hz | hz
    · exact (hB s hs z hz).mono (le_max_left _ _)
    · exact (hC s hs z hz).mono (le_max_right _ _)
  · intro z hz
    obtain ⟨B,hB⟩ := local_bound P i W hc k z (hk hz)
    exact ⟨_,mem_nhdsWithin_of_mem_nhds hB,B,fun s hs w hw => hw s hs⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
