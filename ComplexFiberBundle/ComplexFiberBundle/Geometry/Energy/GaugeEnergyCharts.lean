import ComplexFiberBundle.Geometry.Energy.HitchinRestrictionDifferential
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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace GaugeEnergy
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

variable [CompactSpace X] [T2Space X] (C : HitchinConnection P D)
variable {E T Z H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [TopologicalSpace H]
  {IY : ModelWithCorners ℝ T H} [TopologicalSpace Z] [ChartedSpace H Z]

/-- Ordinary manifold chain rule for the *restricted* norm. The
equality of points is required only in the finite gauge quotient.
Representatives need not be related by a smoothly selected gauge. -/
theorem chart_energy (q : Z → Solution P) (z : Z)
    (W : FamilyOfPairs P E) (b : Z → E) (hb : b z = 0)
    (A : TangentSpace IY z →L[ℝ] E) (hA : HasMFDerivAt IY 𝓘(ℝ,E) b z A)
    (h : ∀ᶠ y in 𝓝 z, (q y).val = projection W (b y)) :
    q z = centralSolution C ∧
    MDifferentiableAt IY 𝓘(ℝ,ℝ) (energy P ∘ q) z ∧
    ∀ v w, Tangent W (A v) w →
      mfderiv IY 𝓘(ℝ,ℝ) (energy P ∘ q) z v = energyD C (tangentClass C w) := by
  obtain ⟨M⟩ := partition_exists j
  obtain ⟨d,hd,e⟩ := differential_on_fields C W.fields
  have hg : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (normValue W.fields M) (b z) d := by
    refine hasMFDerivAt_iff_hasFDerivAt.mpr ?_
    rw [hb]
    exact hd M
  have he : energy P ∘ q =ᶠ[𝓝 z] normValue W.fields M ∘ b := by
    have ht : Tendsto b (𝓝 z) (𝓝 0) := hb ▸ hA.continuousAt
    filter_upwards [h,ht.eventually (gauge_germ W M)] with y hy h'
    rw [Function.comp_apply,energy,hy]
    exact h'
  have hf : HasMFDerivAt IY 𝓘(ℝ,ℝ) (energy P ∘ q) z (d.comp A) :=
    (HasMFDerivAt.comp (f := b) (g := normValue W.fields M) z hg hA).congr_of_eventuallyEq he
  refine ⟨?_,hf.mdifferentiableAt,?_⟩
  · apply Subtype.ext
    rw [h.self_of_nhds,hb,projection_zero]
    rfl
  · intro v w hw
    rw [hf.mfderiv,energyD_eq]
    exact e (A v) w hw.1

/-- Quantitative chart version for the inclusion of a solution locus
in a configuration space. Apply it to any genuine family of solutions. -/
theorem field_chart (q : E → Solution P) (W : FamilyOfPairs P E)
    (h : ∀ᶠ y in 𝓝 (0:E), (q y).val = projection W y) :
    q 0 = centralSolution C ∧
    DifferentiableAt ℝ (energy P ∘ q) 0 ∧
    ∀ v w, Tangent W v w →
      fderiv ℝ (energy P ∘ q) 0 v = energyD C (tangentClass C w) := by
  obtain ⟨M⟩ := partition_exists j
  obtain ⟨d,hd,e⟩ := differential_on_fields C W.fields
  have h' : energy P ∘ q =ᶠ[𝓝 (0:E)] normValue W.fields M := by
    filter_upwards [h,gauge_germ W M] with y hy hs
    rw [Function.comp_apply,energy,hy]
    exact hs
  have hf := (hd M).congr_of_eventuallyEq h'
  refine ⟨Subtype.ext (h.self_of_nhds.trans (projection_zero W)),hf.differentiableAt,?_⟩
  intro v w hw
  rw [hf.fderiv,energyD_eq]
  exact e v w hw.1

end GaugeEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
