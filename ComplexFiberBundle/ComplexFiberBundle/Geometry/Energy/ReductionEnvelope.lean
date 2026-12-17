import ComplexFiberBundle.Geometry.Energy.FixedConnectionMinimum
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem between {f h g : E → ℝ} {a : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f a 0) (hg : DifferentiableAt ℝ g 0) (he : f 0 = g 0)
    (hb : ∀ᶠ x in 𝓝 0, f x ≤ h x ∧ h x ≤ g x) : HasFDerivAt h a 0 := by
  have hm : IsLocalMin (g - f) 0 := by
    filter_upwards [hb] with x hx
    change g 0 - f 0 ≤ g x - f x
    rw [he,sub_self]
    exact sub_nonneg.mpr (hx.1.trans hx.2)
  have hd := hg.hasFDerivAt.sub hf
  have ha := hd.fderiv
  rw [hm.fderiv_eq_zero] at ha
  exact squeeze_fderiv hf (sub_eq_zero.mp ha.symm ▸ hg.hasFDerivAt) he hb

variable [Nonempty X] [T2Space X] [CompactSpace X] [FiniteDimensional ℝ E]

omit [CompactSpace X] in
theorem least_le (C : HitchinConnection P D) (M : Partition j)
    {m : BeltramiRep j} {t : ℝ} (ht : admissible m t) :
    leastEnergy P M m t ≤ infimum C M m t := by
  let _ : Nonempty (Choices P) := ⟨origin P⟩
  have hl : energy P M m (central P) t - t^2 * M.integral (errorDensity P m) ∈
      lowerBounds (Set.range fun R : Ray P => energy P M m (R.q 1) t) := by
    rintro _ ⟨R,rfl⟩
    exact comparison C M ht R
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨K,rfl⟩
  obtain ⟨s,hs,he⟩ := energy_representation C K
  rw [he]
  exact csInf_le ⟨_,hl⟩ (Set.mem_range.mpr ⟨ray P s hs,rfl⟩)

/-- The Dirichlet infimum over compact reductions of the fixed
connection, in the conformal structure induced by a Beltrami family. -/
def reducedEnergy (C : HitchinConnection P D) (M : Partition j)
    (T : E →ₗ[ℝ] baseForms j) (x : E) := infimum C M (rep (T x)) 1

theorem transfer (C : HitchinConnection P D) (M : Partition j)
    (T : E →ₗ[ℝ] baseForms j) {a : E →L[ℝ] ℝ}
    (h : HasFDerivAt (localEnergy P M T) a 0) : HasFDerivAt (reducedEnergy C M T) a 0 := by
  let g := fun x => energy P M (rep (T x)) (central P) 1
  have hg : DifferentiableAt ℝ g 0 := integrated_diff M
    (fun i p => density P (central P) (rep (T p.1)) 1 i p.2)
    (fun i z hz => (joint_density P _ _ _ i z hz).of_le (by simp))
  apply between h hg
  · have he := congrFun (radial P M T (0:E)) 0
    rw [zero_smul,leastEnergy_zero C] at he
    rw [he,← FixedEnergy.at_zero P M 0 (rep (T 0)),← central_energy]
    unfold g energy
    apply M.congr_density
    intro i z _
    simp [density,rep_val]
  · filter_upwards [uniform_small T] with x hx
    refine ⟨least_le C M hx,?_⟩
    have he := (estimates C M hx).2
    rw [← central_energy] at he
    exact he

theorem reducedVariation (C : HitchinConnection P D) (A : E →ₗ[ℝ] BaseTangent j) :
    (∃ T : E →ₗ[ℝ] baseForms j, ∀ x, (baseChanges j).mkQ (T x) = A x) ∧
    ∃ d : E →L[ℝ] ℝ, (∀ x, d x = infinitesimalEnergy C (A x,0)) ∧
      ∀ (M : Partition j) (T : E →ₗ[ℝ] baseForms j),
        (∀ x, (baseChanges j).mkQ (T x) = A x) → HasFDerivAt (reducedEnergy C M T) d 0 := by
  obtain ⟨hl,d,hd,h⟩ := variation C A
  exact ⟨hl,d,hd,fun M T ht => transfer C M T (h M T ht)⟩

end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
