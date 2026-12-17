import ComplexFiberBundle.Geometry.Energy.DirichletBeltramiChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue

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



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def localEnergy (P : HiggsData J) (M : Partition j)
    (T : E →ₗ[ℝ] baseForms j) (x : E) :=
  leastEnergy P M (rep (T x)) 1

omit [FiniteDimensional ℝ E] in
theorem radial (P : HiggsData J) (M : Partition j) (T : E →ₗ[ℝ] baseForms j) (x : E) :
    (fun t : ℝ => localEnergy P M T (t • x)) = leastEnergy P M (rep (T x)) := by
  have he (t : ℝ) (i : ι) (z : ℂ) :
      ((1:ℝ):ℂ)*higgsFactor*(rep (T (t • x))).v i z =
        (t:ℂ)*higgsFactor*(rep (T x)).v i z := by
    rw [rep_val,rep_val,map_smul,ofReal_one,one_mul]
    change higgsFactor*((t:ℂ) * (T x).val i z) = _
    ring
  funext t
  have hd (a : Hol J) : density P a (rep (T (t • x))) 1 = density P a (rep (T x)) t := by
    funext i z
    simp only [density,he]
  simp only [localEnergy,leastEnergy,energy,hd]

variable [CompactSpace X] [T2Space X]

theorem differentiable (C : HitchinConnection P D)
    (M : Partition j) (T : E →ₗ[ℝ] baseForms j) :
    DifferentiableAt ℝ (localEnergy P M T) 0 := by
  let f := fun x => energy P M (rep (T x)) (central P) 1
  let g := fun x => M.integral (errorDensity P (rep (T x)))
  have hf : DifferentiableAt ℝ f 0 := integrated_diff M
    (fun i p => density P (central P) (rep (T p.1)) 1 i p.2)
    (fun i z hz => (joint_density P _ _ _ i z hz).of_le (by simp))
  have hg : DifferentiableAt ℝ g 0 := integrated_diff M
    (fun i p => errorDensity P (rep (T p.1)) i p.2)
    (fun i z hz => (joint_error P _ i z hz).of_le (by simp))
  have hz : g 0 = 0 := by simp [g,errorDensity,rep_val,Partition.integral]
  apply differentiable_envelope hf hg hz
  filter_upwards [uniform_small T] with x hx
  have h := bounds C M hx
  rw [← central_energy,one_pow,one_mul] at h
  exact h

theorem evaluate (C : HitchinConnection P D) (M : Partition j)
    (T : E →ₗ[ℝ] baseForms j) (x : E) :
    fderiv ℝ (localEnergy P M T) 0 x =
      infinitesimalEnergy C ((baseChanges j).mkQ (T x),0) := by
  have hx : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  have hf : HasDerivAt (leastEnergy P M (rep (T x))) (fderiv ℝ (localEnergy P M T) 0 x) 0 := by
    rw [← radial]
    have h := (differentiable C M T).hasFDerivAt
    rw [← zero_smul ℝ x] at h
    simpa only [zero_smul,Function.comp_def] using h.comp_hasDerivAt 0 hx
  let m := rep (T x)
  have h₀ : leastEnergy P M m 0 = FixedEnergy.energy P M 0 m 0 := by
    rw [leastEnergy_zero C,FixedEnergy.at_zero]
  have ht := touching_trial C M M m 0 _ hf.differentiableAt h₀
    ((admissible_near m).mono (fun _ h => (bounds C M h).2))
  have hq : baseEquiv j (classOf m) = (baseChanges j).mkQ (T x) :=
    congrArg (baseChanges j).mkQ (show baseForm m = T x from Subtype.ext (rep_val (T x)))
  rw [hq,map_zero,← infinitesimalEnergy_eq C M] at ht
  exact hf.unique ht

omit [CompactSpace X] [T2Space X] [FiniteDimensional ℝ E] in
theorem lift_forms (A : E →ₗ[ℝ] BaseTangent j) :
    ∃ T : E →ₗ[ℝ] baseForms j, ∀ x, (baseChanges j).mkQ (T x) = A x := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective
    ((baseChanges j).mkQ.restrictScalars ℝ) (LinearMap.range_eq_top.mpr (baseChanges j).mkQ_surjective)
  exact ⟨s.comp A,fun x => LinearMap.congr_fun hs (A x)⟩

/-- Fréchet differentiability at the central harmonic reduction for every
finite dimensional linear family of Beltrami classes. Its differential
is the same for all coefficient lifts of the given family. -/
theorem variation (C : HitchinConnection P D) (A : E →ₗ[ℝ] BaseTangent j) :
    (∃ T : E →ₗ[ℝ] baseForms j, ∀ x, (baseChanges j).mkQ (T x) = A x) ∧
    ∃ d : E →L[ℝ] ℝ, (∀ x, d x = infinitesimalEnergy C (A x,0)) ∧
      ∀ (M : Partition j) (T : E →ₗ[ℝ] baseForms j),
        (∀ x, (baseChanges j).mkQ (T x) = A x) → HasFDerivAt (localEnergy P M T) d 0 := by
  obtain ⟨T,hT⟩ := lift_forms A
  obtain ⟨N⟩ := partition_exists j
  let d := fderiv ℝ (localEnergy P N T) 0
  have hd (x : E) : d x = infinitesimalEnergy C (A x,0) := by
    rw [← hT x]
    exact evaluate C N T x
  refine ⟨⟨T,hT⟩,d,hd,?_⟩
  intro M S hS
  have he : fderiv ℝ (localEnergy P M S) 0 = d := by
    ext x
    rw [evaluate C,hS,hd]
  exact he ▸ (differentiable C M S).hasFDerivAt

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
  {K : CompactForm V G} {C : HitchinConnection P D}


/-- The marked isomonodromic value of the Fréchet derivative of the
Jacobi-ray infimum. The endpoint fields solve the Jacobi equation with
central Chern initial data. No choice of a smooth minimum is made. -/
theorem firstVariation [ConnectedSpace X]
    {U : Transport X G} (B : Frames V A U (ofHitchin C))
    (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ν : TeichTangent R.surface) (A : E →ₗ[ℝ] BaseTangent j)
    (x : E) (hx : A x = baseEquiv j (markedBaseMap B R hj hl ν)) :
    let ξ := markedBaseMap B R hj hl ν
    Reads B R hj hl (R.lift ν) (A x,0) ∧
    (∃ T : E →ₗ[ℝ] baseForms j, ∀ y, (baseChanges j).mkQ (T y) = A y) ∧
    ∃ d : E →L[ℝ] ℝ, (∀ y, d y = infinitesimalEnergy C (A y,0)) ∧
      (∀ (M : Partition j) (T : E →ₗ[ℝ] baseForms j),
        (∀ y, (baseChanges j).mkQ (T y) = A y) → HasFDerivAt (localEnergy P M T) d 0) ∧
      ∀ (N : Partition j) (m : BeltramiRep j), classOf m = ξ →
        d x = 2 * beltramiInner P N m ∧
        2 * beltramiInner P N m = 4 * (quarterIntegral ξ (higgsSquare P)).re := by
  obtain ⟨hlift,d,hd,he⟩ := variation C A
  obtain ⟨hr,_,hv,_⟩ := firstVariationOnMarkedTangents B R hj hl ν
  refine ⟨by rw [hx]; exact hr,hlift,d,hd,he,?_⟩
  intro N m hm
  rw [hd,hx]
  exact (hv N N m hm).2

end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
