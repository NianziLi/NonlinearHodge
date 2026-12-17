import ComplexFiberBundle.Geometry.HodgeVariation.MixedJetTransition
import ComplexFiberBundle.Geometry.HodgeVariation.FullArrayGaugeBound

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect.CompactJet SmoothKernel CurveStokes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace LinearizedHodge

variable {X ι α : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {k : ℕ}

abbrev MixedArray (L : Type*) [AddCommGroup L] [Module ℂ L] [Fintype α]
    {W : α → Set ℂ} (μ : ∀ a, Measure (W a)) (k : ℕ) :=
  JetSpace (W := fun a : α × Fin (Module.finrank ℂ L) => W a.1) (fun a => μ a.1) k

variable [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)}

/-- Disk measurements of every adjoint coordinate and ordered spatial
derivative of the mixed form through order k. -/
def MixedRows (i : α → ι) (y : MixedArray L μ k) (η : MixedForm J) : Prop :=
  ∀ (a : α × Fin (Module.finrank ℂ L)) (r : Index k), ∀ᵐ z : W a.1 ∂(μ a.1),
    y a r z = spatial (dirs r)
      (fun x => (Module.finBasis ℂ L).coord a.2 (η.val (i a.1) x)) z.val

namespace GaugeSource

theorem window_bound (i : α → ι) (hm : ∀ a, DiskArea (μ a))
    (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (η : ℕ → MixedForm J) (y : ℕ → MixedArray L μ k)
    (hy : ∀ n, MixedRows i (y n) (η n)) {C : ℝ} (hC : ∀ n, ‖y n‖ ≤ C) :
    ∀ a, ScalarJets (interior (W a)) k (fun n => (η n).val (i a)) := by
  intro a
  apply ScalarJets.of_basis isOpen_interior
  intro b
  let f (n : ℕ) (z : ℂ) := (Module.finBasis ℂ L).coord b ((η n).val (i a) z)
  have hs (n : ℕ) (z) (hz : z ∈ W a) : ContDiffAt ℝ ∞ (f n) z :=
    (η n).property.2.1 _ _ (hw a hz) _
  apply JetBound.of_axes isOpen_interior (fun n z hz => hs n z (interior_subset hz))
  intro r K _ hi
  have hW : IsCompact (W a) := by
    obtain ⟨x,R,_,he⟩ := (hm a).1
    rw [he]
    exact isCompact_closedBall _ _
  refine ⟨C,fun n => ?_⟩
  have hL : ContinuousOn (spatial (dirs r) (f n)) (W a) :=
    fun z hz => (spatial_smooth (hs n z hz) _).continuousAt.continuousWithinAt
  refine (lp_subset (lp_compact hW hL) (hi.trans interior_subset)).trans ?_
  rw [← disk_area_norm (hm a) (y n (a,b) r) (f := spatial (dirs r) (f n)) (hy n (a,b) r)]
  exact (PiLp.norm_apply_le (y n (a,b)) r).trans
    ((PiLp.norm_apply_le (y n) (a,b)).trans (hC n))

/-- Bounded mixed-form measurements give the chart bounds needed for
the Sobolev inverse, independently of the choice of parameter norm. -/
theorem mixed_bound {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (i : α → ι) (hm : ∀ a, DiskArea (μ a))
    (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (t : MixedForm J →ₗ[ℂ] N) (T : N →L[ℂ] MixedArray L μ k)
    (h : ∀ η, MixedRows i (T (t η)) η) :
    ∀ η : ℕ → MixedForm J, (∀ n, ‖t (η n)‖ ≤ 1) →
      ∀ q, ScalarJets (j.e q).target k (fun n => (η n).val q) := by
  intro η hη
  refine ScalarJets.from_mixed_windows i hc η (window_bound i hm hw η
    (fun n => T (t (η n))) (fun n => h (η n)) (C := ‖T‖ * 1) ?_)
  exact fun n => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hη n) (norm_nonneg _))

end GaugeSource
end LinearizedHodge
end ComplexFiberBundle.Geometry.HodgeVariation
end
