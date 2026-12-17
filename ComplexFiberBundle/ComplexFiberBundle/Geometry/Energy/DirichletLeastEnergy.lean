import ComplexFiberBundle.Geometry.Energy.DirichletComparison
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

/-- Squeeze by differentiable functions with the same one-jet. No continuity
of the middle function is assumed. -/
theorem squeezed {f g h : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g a 0) (he : f 0 = g 0)
    (hs : ∀ᶠ t in 𝓝 0, f t ≤ h t ∧ h t ≤ g t) : HasDerivAt h a 0 := by
  have h0 : h 0 = g 0 := le_antisymm hs.self_of_nhds.2 (he ▸ hs.self_of_nhds.1)
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [hf.isLittleO.def hε,hg.isLittleO.def hε,hs] with t h₁ h₂ ht
  simp only [Real.norm_eq_abs,he,h0,abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [ht.1,ht.2]

/-- Infimum over the end fields of all Hermitian Jacobi rays, in the
varying Beltrami structure. -/
def leastEnergy (P : HiggsData J) (M : Partition j) (m : BeltramiRep j) (t : ℝ) :=
  sInf (Set.range fun R : Ray P => energy P M m (R.q 1) t)

theorem bounds [T2Space X] (C : HitchinConnection P D) (M : Partition j)
    {m : BeltramiRep j} {t : ℝ} (ht : admissible m t) :
    FixedEnergy.energy P M 0 m t - t^2 * M.integral (errorDensity P m) ≤ leastEnergy P M m t ∧
    leastEnergy P M m t ≤ FixedEnergy.energy P M 0 m t := by
  rw [← central_energy]
  let : Nonempty (Ray P) := ⟨trivialRay P⟩
  have hl : energy P M m (central P) t - t^2 * M.integral (errorDensity P m) ∈
      lowerBounds (Set.range fun R : Ray P => energy P M m (R.q 1) t) := by
    rintro _ ⟨R,rfl⟩
    exact comparison C M ht R
  exact ⟨le_csInf (Set.range_nonempty _) hl,
    csInf_le ⟨_,hl⟩ (Set.mem_range.mpr ⟨trivialRay P,rfl⟩)⟩

theorem leastEnergy_zero [T2Space X] (C : HitchinConnection P D) (M : Partition j)
    (m : BeltramiRep j) :
    leastEnergy P M m 0 = 2 * M.integral (fun i z => normCross P (center P) (center P) i z) := by
  rw [← FixedEnergy.at_zero P M 0 m]
  obtain ⟨h,k⟩ := bounds C M (admissible_zero m)
  exact le_antisymm k (by simpa using h)

theorem leastEnergy_deriv [T2Space X] [CompactSpace X]
    (C : HitchinConnection P D) (M : Partition j) (m : BeltramiRep j) :
    HasDerivAt (leastEnergy P M m)
      (infinitesimalEnergy C (baseEquiv j (classOf m),0)) 0 := by
  have h := trial_energy C M m 0
  rw [map_zero] at h
  have k := h.sub (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (M.integral (errorDensity P m)))
  have hl : HasDerivAt (fun t => FixedEnergy.energy P M 0 m t - t^2 * M.integral (errorDensity P m))
      (infinitesimalEnergy C (baseEquiv j (classOf m),0)) 0 := by simpa using! k
  exact squeezed hl h (by simp) ((admissible_near m).mono (fun _ ht => bounds C M ht))

end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
