import ComplexFiberBundle.Geometry.PeriodMaps.FiniteDiskCover
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
namespace RealPeriod
namespace Cohomology

variable {n : ℕ}

open RelativeCurve RelativeDifferential
variable {C : Type} [TopologicalSpace C] [ChartedSpace (Coord 1) C]
  [IsManifold 𝓘(ℂ, Coord 1) ∞ C] [CompactSpace C]


/-- A priori control by a compact operator forces finite dimension even
without a completeness hypothesis on the domain of the embedding. -/
theorem finite_from_compact {V X Z : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : V →ₗ[ℂ] X) (he : Function.Injective e)
    (K : X →L[ℂ] Z) (hK : IsCompactOperator K)
    {M : ℝ} (hM : 0 < M) (h : ∀ v, ‖e v‖ ≤ M * ‖K (e v)‖) : FiniteDimensional ℂ V := by
  let W := (LinearMap.range e).topologicalClosure
  let A : W →L[ℂ] Z := K.comp W.subtypeL
  have hb : AntilipschitzWith ⟨M,hM.le⟩ A := by
    apply A.antilipschitz_of_bound
    have hc : IsClosed {x : X | ‖x‖ ≤ M * ‖K x‖} :=
      isClosed_le continuous_norm (continuous_const.mul K.continuous.norm)
    have hh : ↑(LinearMap.range e) ⊆ {x : X | ‖x‖ ≤ M * ‖K x‖} := by
      rintro _ ⟨v,rfl⟩
      exact h v
    exact fun x => closure_minimal hh hc x.property
  let _ : CompleteSpace W :=
    (LinearMap.range e).isClosed_topologicalClosure.isComplete.completeSpace_coe
  have hk : IsCompactOperator A := hK.comp_clm W.subtypeL
  obtain ⟨S,hS,hN⟩ := hk
  have hc : IsCompactOperator (id : W → W) :=
    ⟨A ⁻¹' S,(hb.isClosedEmbedding A.uniformContinuous).isCompact_preimage hS,hN⟩
  let _ : LocallyCompactSpace W := isCompactOperator_id_iff_locallyCompactSpace.mp hc
  let _ : FiniteDimensional ℂ W := FiniteDimensional.of_locallyCompactSpace ℂ
  let _ : FiniteDimensional ℂ (LinearMap.range e) :=
    Submodule.finiteDimensional_of_le (LinearMap.range e).le_topologicalClosure
  exact (LinearEquiv.ofInjective e he).symm.finiteDimensional

theorem finite_kernel : FiniteDimensional ℂ (FormsKer C) := by
  obtain ⟨S,hS⟩ := ChartDisk.cover (C := C)
  obtain ⟨M,hM,h⟩ := ChartDisk.vector_bound S hS
  exact finite_from_compact (ChartDisk.vector S) (ChartDisk.vector_injective S hS)
    (ChartDisk.shrink S) (ChartDisk.compact_shrink S) hM h

variable [T2Space C] [MeasurableSpace C] [BorelSpace C]

theorem finite_hol {om : Forms 1 C} (ho : Kahler om) : FiniteDimensional ℂ (HolOne 1 C) := by
  let _ : FiniteDimensional ℂ (FormsKer C) := finite_kernel
  exact Module.Finite.of_surjective (conjugateKernel ho).toLinearMap
    (conjugateKernel ho).surjective

theorem finite_top {om : Forms 1 C} (ho : Kahler om) : FiniteDimensional ℂ (TopOne C) := by
  let _ := finite_hol ho
  exact (doubled ho).symm.finiteDimensional

theorem twice_hol {om : Forms 1 C} (ho : Kahler om) :
    Module.finrank ℂ (TopOne C) = 2 * Module.finrank ℂ (HolOne 1 C) := by
  let _ := finite_hol ho
  exact rank_twice ho

theorem equal_rank {D : Type} [TopologicalSpace D] [ChartedSpace (Coord 1) D]
    [IsManifold 𝓘(ℂ, Coord 1) ∞ D] [CompactSpace D] [T2Space D] [MeasurableSpace D]
    [BorelSpace D] {om : Forms 1 C} {om' : Forms 1 D} (ho : Kahler om) (ho' : Kahler om')
    (e : C ≃ₜ D) :
    Module.finrank ℂ (HolOne 1 C) = Module.finrank ℂ (HolOne 1 D) := by
  have h := (transport e).finrank_eq
  rw [twice_hol ho,twice_hol ho'] at h
  omega

end Cohomology

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
