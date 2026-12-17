import ComplexFiberBundle.Geometry.Energy.HarmonicComparison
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

namespace Reduction
open Evolution
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
variable {R : HiggsData J}

namespace Harmonic
open MetricJet

section
variable [Nonempty X] (C : HitchinConnection P D)

def IsHarmonic (C : HitchinConnection P D) (m : BeltramiRep j) (t : ℝ)
    (ht : admissible m t) (K : Choices P) : Prop :=
  Closed C (alter P K) (component C K)
    (rotated (alter P K) (component C K) m t ht)

omit [Nonempty X] [FiniteDimensional ℂ L] in
private theorem rotate_zero (x y : L) :
    (-I / 2:ℂ) • (splitCoeff x y I - I • splitCoeff x y (-1)) = x := by
  have h : splitCoeff x y I - I • splitCoeff x y (-1) = I • (x + x) := by
    simp only [splitCoeff,map_neg,map_one,conj_I,neg_smul,one_smul,smul_add,smul_neg]
    abel
  rw [h,← two_smul ℂ,smul_smul,smul_smul,show (-I / 2:ℂ) * I * 2 = 1 by
    ring_nf
    simp,one_smul]

omit [Nonempty X] in
theorem rotated_zero (P : HiggsData J) (a : Hol J) (m : BeltramiRep j) :
    rotated P a m 0 (admissible_zero m) = a := by
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · rw [rotated_val _ _ _ _ _ i z hz]
    simp only [ofReal_zero,zero_mul,structure_zero,mul_one,I_mul_I,realForm,rotate_zero]
  · rw [(rotated P a m 0 (admissible_zero m)).property.1 i z hz,a.property.1 i z hz]

theorem origin_harmonic (m : BeltramiRep j) :
    IsHarmonic C m 0 (admissible_zero m) (origin P) := by
  unfold IsHarmonic
  rw [component_origin,rotated_zero]
  change Closed C P (central P) (central P)
  intro i z hz
  have h : ChernAt P i (fun w => P.dag i w (higgsPart P i w)) z 0 := by
    simp only [ChernAt,dag_square,map_zero]
    exact C.holomorphic i z hz
  rw [(ofHitchin C).formula i z hz] at h
  refine ⟨0,_,C.holomorphic i z hz,h,?_⟩
  simp only [ofHitchin,connectionZ,connectionBar,central,adjointPart,add_sub_cancel_right,
    sub_self,zero_lie,zero_add,zero_sub,neg_add_cancel]

variable [T2Space X]

theorem minimizes (M : Partition j) {m : BeltramiRep j} {t : ℝ}
    {ht : admissible m t} {K : Choices P} (h : IsHarmonic C m t ht K) :
    IsMinOn (value C M m t) univ K := by
  intro S _
  exact comparison_all C K.property S.property (component_spec C K) (component_spec C S) ht h M

theorem equals_infimum (M : Partition j) {m : BeltramiRep j} {t : ℝ}
    {ht : admissible m t} {K : Choices P} (h : IsHarmonic C m t ht K) :
    value C M m t K = infimum C M m t := by
  have h₀ : value C M m t K ∈ lowerBounds (range (value C M m t)) := by
    rintro _ ⟨S,rfl⟩
    exact minimizes C M h (mem_univ S)
  exact le_antisymm (le_csInf ⟨_,Set.mem_range_self K⟩ h₀)
    (csInf_le ⟨_,h₀⟩ (Set.mem_range_self K))


/-- The parameters at which the harmonic equation has a solution. -/
def realized (C : HitchinConnection P D) (m : BeltramiRep j) : Set ℝ :=
  {t | ∃ (ht : admissible m t) (K : Choices P), IsHarmonic C m t ht K}

/-- The energy of a chosen harmonic solution. Its value outside the
realized locus is immaterial to the derivative within that locus. -/
def solutionValue (C : HitchinConnection P D) (M : Partition j) (m : BeltramiRep j) (t : ℝ) :=
  by
    classical
    exact if h : t ∈ realized C m then value C M m t h.choose_spec.choose else 0

theorem solutionValue_eq (M : Partition j) (m : BeltramiRep j) {t : ℝ}
    (h : t ∈ realized C m) : solutionValue C M m t = infimum C M m t := by
  classical
  rw [solutionValue,dite_eq_left h]
  exact equals_infimum C M h.choose_spec.choose_spec

omit [T2Space X] in
theorem realized_zero (m : BeltramiRep j) : (0:ℝ) ∈ realized C m :=
  ⟨_,_,origin_harmonic C m⟩


variable [CompactSpace X]

/-- The envelope simultaneously extends the actual values at all
harmonic points and is Fréchet differentiable in the conformal parameters.
No existence, continuity or differentiability of a family of harmonic
reductions is required. -/
theorem energyExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] BaseTangent j) :
    (∃ T : E →ₗ[ℝ] baseForms j, ∀ y, (baseChanges j).mkQ (T y) = A y) ∧
    ∃ d : E →L[ℝ] ℝ, (∀ y, d y = infinitesimalEnergy C (A y,0)) ∧
      ∀ (M : Partition j) (T : E →ₗ[ℝ] baseForms j),
        (∀ y, (baseChanges j).mkQ (T y) = A y) →
        HasFDerivAt (reducedEnergy C M T) d 0 ∧
        ∀ (y : E) (ht : admissible (rep (T y)) 1) (K : Choices P),
          IsHarmonic C (rep (T y)) 1 ht K →
          value C M (rep (T y)) 1 K = reducedEnergy C M T y := by
  obtain ⟨hl,d,hd,he⟩ := reducedVariation C A
  exact ⟨hl,d,hd,fun M T hT => ⟨he M T hT,fun _ _ _ hk => equals_infimum C M hk⟩⟩

end

variable [T2Space X] [CompactSpace X] (C : HitchinConnection P D)

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {K : CompactForm V G}



theorem markedExtension [ConnectedSpace X] {U : Transport X G}
    (B : Frames V A U (ofHitchin C))
    (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ν : TeichTangent R.surface) :
    let ξ := markedBaseMap B R hj hl ν
    let y : BaseTangent j × FlatQuotient P := (baseEquiv j ξ,0)
    Reads B R hj hl (R.lift ν) y ∧
    ∀ (M N : Partition j) (m : BeltramiRep j), classOf m = ξ →
      IsHarmonic C m 0 (admissible_zero m) (origin P) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∃ ht : admissible m t, ∀ k : Choices P,
        IsHarmonic C m t ht k → value C M m t k = infimum C M m t) ∧
      HasDerivAt (infimum C M m) (2 * beltramiInner P N m) 0 ∧
      HasDerivWithinAt (solutionValue C M m) (2 * beltramiInner P N m) (realized C m) 0 ∧
      2 * beltramiInner P N m = 4 * (quarterIntegral ξ (higgsSquare P)).re := by
  obtain ⟨hr,_,hm⟩ := markedVariation B R hj hl ν
  refine ⟨hr,?_⟩
  intro M N m h
  obtain ⟨_,_,hd,he,hq⟩ := hm M N m h
  rw [he] at hd
  refine ⟨origin_harmonic C m,?_,hd,?_,hq⟩
  · filter_upwards [admissible_near m] with t ht
    exact ⟨ht,fun _ hk => equals_infimum C M hk⟩
  · exact hd.hasDerivWithinAt.congr (fun _ hx => solutionValue_eq C M m hx)
      (solutionValue_eq C M m (realized_zero C m))

end Harmonic
end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
