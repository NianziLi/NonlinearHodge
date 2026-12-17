import ComplexFiberBundle.Geometry.Energy.SemiharmonicParameterDerivative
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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Horizontal

variable [T2Space X] [CompactSpace X] (C : HitchinConnection P D)

/-- Testing a covector by differentiating the actual squared norm
on ambient Higgs fields with specified semiharmonic first jet. -/
def Tests (d : SemiharmonicTangent C →ₗ[ℝ] ℝ) : Prop :=
  ∀ (M : Partition j) (F : Family ℝ j) (W : Fields P F)
    (w : semiharmonicTriples P), Velocity W 1 w →
      HasDerivAt (normValue W M) (d (tangentClass C w)) 0

omit [T2Space X] in
theorem tests_exist (x : SemiharmonicTangent C) :
    ∃ (w : semiharmonicTriples P) (F : Family ℝ j) (W : Fields P F),
      tangentClass C w = x ∧ FirstVariation w (velocity w) ∧ Velocity W 1 w ∧
      ∀ᶠ t in 𝓝 (0:ℝ), small (beltrami F t) ∧
        ∀ i z, z ∈ (j.e i).target → ∀ v,
          let e := structureAt ((beltrami F t).v i z)
          e (e v) = -v ∧ higgs (W.a t) (beltrami F t) i z (e v) =
            I • higgs (W.a t) (beltrami F t) i z v := by
  obtain ⟨w,rfl⟩ := tangentClass_surjective C x
  let F := line (curvePart w)
  refine ⟨w,F,linearFields w,rfl,fixed_first w,linear_velocity w,?_⟩
  filter_upwards [Parametric.uniform_small F] with t ht
  have h := beltrami_small F ht
  exact ⟨h,fun i z hz v => ⟨BeltramiEnergy.square (h i z hz) v,higgs_type _ _ h i z hz v⟩⟩

theorem tests_unique :
    ∃! d : SemiharmonicTangent C →ₗ[ℝ] ℝ, Tests C d := by
  obtain ⟨M⟩ := partition_exists j
  have ht : Tests C (quotientSlope C M) := by
    intro N F W w hw
    have h := along_fields C N hw
    rw [quotientSlope_independent C N M] at h
    simpa only [smul_eq_mul,mul_one] using h
  refine ⟨quotientSlope C M,ht,?_⟩
  intro d hd
  apply LinearMap.ext
  intro x
  obtain ⟨w,F,W,rfl,_,h,_⟩ := tests_exist C x
  exact (hd M F W w h).unique (ht M F W w h)

/-- The intrinsic real energy differential at the semiharmonic tangent
quotient. Its defining tests mention neither horizontality nor φ. -/
def normDifferential : SemiharmonicTangent C →ₗ[ℝ] ℝ :=
  (tests_unique C).exists.choose

theorem normDifferential_eq (M : Partition j) :
    normDifferential C = quotientSlope C M := by
  refine (tests_unique C).unique (tests_unique C).exists.choose_spec ?_
  intro N F W w hw
  have h := along_fields C N hw
  rw [quotientSlope_independent C N M] at h
  simpa only [smul_eq_mul,mul_one] using h

theorem differential_on_fields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Family E j} (W : Fields P F) :
    ∃ d : E →L[ℝ] ℝ, (∀ M : Partition j, HasFDerivAt (normValue W M) d 0) ∧
      ∀ v w, Velocity W v w → d v = normDifferential C (tangentClass C w) := by
  obtain ⟨M⟩ := partition_exists j
  refine ⟨fderiv ℝ (normValue W M) 0,?_,?_⟩
  · intro N
    rw [show normValue W N = normValue W M from funext fun _ =>
      chartEnergy_independent P N M _ _]
    exact (norm_diff W M).hasFDerivAt
  · intro v w hw
    rw [normDifferential_eq C M]
    exact fields_fderiv C M hw


/-- A parametrized pullback of the joint Higgs norm. The derivative
along a vector uses only the semiharmonic first jet at that vector. -/
theorem manifold_norm {E T Y H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [TopologicalSpace H]
    {IY : ModelWithCorners ℝ T H} [TopologicalSpace Y] [ChartedSpace H Y]
    {F : Family E j} (W : Fields P F) (b : Y → E) (y : Y) (hb : b y = 0)
    (A : TangentSpace IY y →L[ℝ] E) (hA : HasMFDerivAt IY 𝓘(ℝ,E) b y A)
    (M : Partition j) :
    MDifferentiableAt IY 𝓘(ℝ,ℝ) (normValue W M ∘ b) y ∧
    ∀ v w, Velocity W (A v) w →
      mfderiv IY 𝓘(ℝ,ℝ) (normValue W M ∘ b) y v = normDifferential C (tangentClass C w) := by
  obtain ⟨d,hd,e⟩ := differential_on_fields C W
  have hg : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (normValue W M) (b y) d := by
    refine hasMFDerivAt_iff_hasFDerivAt.mpr ?_
    rw [hb]
    exact hd M
  have h : HasMFDerivAt IY 𝓘(ℝ,ℝ) (normValue W M ∘ b) y (d.comp A) :=
    HasMFDerivAt.comp (f := b) (g := normValue W M) y hg hA
  refine ⟨h.mdifferentiableAt,?_⟩
  intro v w hw
  rw [h.mfderiv]
  exact e _ w hw

end Horizontal

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
