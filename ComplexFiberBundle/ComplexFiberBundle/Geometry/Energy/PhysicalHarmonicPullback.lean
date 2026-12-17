import ComplexFiberBundle.Geometry.Energy.HarmonicParameterLocus
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace Dirichlet
open BeltramiEnergy Set


namespace Parametric
open Reduction Reduction.Harmonic MetricJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (F : Family E j) [Nonempty X] [T2Space X] [CompactSpace X]
  (C : HitchinConnection P D)

theorem physical_differential :
    ∃ d : E →L[ℝ] ℝ, (∀ M : Partition j, HasFDerivAt (envelope F C M) d 0 ∧
      HasFDerivWithinAt (selected F C M) d (locus F C) 0) ∧
      ∀ v, d v = infinitesimalEnergy C (baseEquiv j (classOf (direction F v)),0) := by
  obtain ⟨d,h,e⟩ := differential F C
  exact ⟨d,fun M => ⟨h M,(h M).hasFDerivWithinAt.congr
    (fun _ hx => selected_eq F C M hx) (selected_eq F C M (zero_mem F C))⟩,e⟩

variable {T Y H : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace H] {IY : ModelWithCorners ℝ T H} [TopologicalSpace Y]
  [ChartedSpace H Y]

/-- Pull back to an arbitrary manifold. Only the projected parameter
has to be differentiable. No regularity in the choice of reductions is needed. -/
theorem physical_pullback (W : Y → Point F C) (y : Y) (h : (W y).x = 0)
    (A : TangentSpace IY y →L[ℝ] E)
    (hA : HasMFDerivAt IY 𝓘(ℝ,E) (fun z => (W z).x) y A) :
    ∃ d : TangentSpace IY y →L[ℝ] ℝ,
      (∀ M : Partition j, HasMFDerivAt IY 𝓘(ℝ,ℝ) (physical F C M ∘ W) y d) ∧
      ∀ v, d v = infinitesimalEnergy C (baseEquiv j (classOf (direction F (A v))),0) := by
  obtain ⟨d,hd,e⟩ := differential F C
  refine ⟨d.comp A,?_,fun v => e (A v)⟩
  intro M
  have eq : physical F C M ∘ W = envelope F C M ∘ (fun z => (W z).x) :=
    funext fun z => physical_eq F C M (W z)
  rw [eq]
  have hg : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (envelope F C M) (W y).x d := by
    refine hasMFDerivAt_iff_hasFDerivAt.mpr ?_
    rw [h]
    exact hd M
  exact HasMFDerivAt.comp (f := fun z => (W z).x) (g := envelope F C M) y hg hA

/-- The physical metric is allowed to vary arbitrarily from point to
point, and only the germ of the equation around the tested point is used. -/
theorem local_pullback (M : Partition j) (b : Y → E) (e : Y → ℝ)
    (y : Y) (h : b y = 0) (A : TangentSpace IY y →L[ℝ] E)
    (hA : HasMFDerivAt IY 𝓘(ℝ,E) b y A)
    (he : ∀ᶠ z in 𝓝 y, ∃ (ht : admissible (F.m (b z)) 1) (K : Choices P),
      IsHarmonic C (F.m (b z)) 1 ht K ∧ e z = value C M (F.m (b z)) 1 K) :
    HasMFDerivAt IY 𝓘(ℝ,ℝ) e y ((fderiv ℝ (envelope F C M) 0).comp A) ∧
    ∀ v, mfderiv IY 𝓘(ℝ,ℝ) e y v =
      infinitesimalEnergy C (baseEquiv j (classOf (direction F (A v))),0) := by
  obtain ⟨d,hd,ed⟩ := differential F C
  rw [(hd M).fderiv]
  have hg : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (envelope F C M) (b y) d := by
    refine hasMFDerivAt_iff_hasFDerivAt.mpr ?_
    rw [h]
    exact hd M
  have eq : e =ᶠ[𝓝 y] envelope F C M ∘ b := by
    filter_upwards [he] with z hz
    obtain ⟨ht,K,hK,hz⟩ := hz
    exact hz.trans (equals_infimum C M hK)
  have h' : HasMFDerivAt IY 𝓘(ℝ,ℝ) e y (d.comp A) :=
    (HasMFDerivAt.comp (f := b) (g := envelope F C M) y hg hA).congr_of_eventuallyEq eq
  exact ⟨h',fun v => by rw [h'.mfderiv]; exact ed (A v)⟩

end Parametric
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
