import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
import Mathlib.Analysis.Complex.CauchyIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open private barValue recoverSemiharmonic from
  ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage

/-- The ordinary z derivative of the Beltrami coefficient is prescribed
by the connection coefficient of the base metric. -/
def base_condition (s : semiharmonicTriples P) (lam : ι → ℂ → ℂ) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    ScalarBar (fun w => star (s.val.1 i w)) z (star (lam i z * s.val.1 i z))

namespace FirstOrder

theorem conjugate_derivative {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    ScalarBar (fun w => star (f w)) z (star (deriv f z)) := by
  have hf := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨_,Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf,?_⟩
  change star (Complex.I * deriv f z) =
    Complex.I * (star (1 * deriv f z) - 2 * star (deriv f z))
  simp only [Complex.star_def,one_mul,map_mul,Complex.conj_I]
  ring

omit [FiniteDimensional ℂ L] in
theorem hol_higgs (P : HiggsData J) (k : ι) (ℓ : L →ₗ[ℂ] ℂ) :
    DifferentiableOn ℂ (fun w => ℓ (higgsPart P k w)) (j.e k).target := by
  intro z hz
  simp only [higgsPart,map_smul,smul_eq_mul]
  exact ((P.H.hol k z hz ℓ).const_mul _).differentiableWithinAt

variable (M : HitchinConnection P D)

def baseTerm (lam : ι → ℂ → ℂ) (k : ι) (ℓ : L →ₗ[ℂ] ℂ) (z : ℂ) : ℂ :=
  deriv (fun w => ℓ (higgsPart P k w)) z + lam k z * ℓ (higgsPart P k z) +
    ℓ ⁅M.A k z,higgsPart P k z⁆

include M in
theorem beta (s : semiharmonicTriples P) (k : ι) (z : ℂ) (hz : z ∈ (j.e k).target)
    (ℓ : L →ₗ[ℂ] ℂ) :
    ScalarBar (fun w => star (ℓ (s.val.2.1.val k w))) z
      (star (ℓ ⁅adjointPart P k z,s.val.2.2.val k z⁆ - ℓ ⁅M.A k z,s.val.2.1.val k z⁆)) := by
  have hh := (chern_in_frame M k z hz _ _).mp ((recoverSemiharmonic s).gauge k z hz) ℓ
  rw [map_sub] at hh
  exact hh

include M in
theorem psi (s : semiharmonicTriples P) {lam : ι → ℂ → ℂ} (h : base_condition s lam)
    (k : ι) (z : ℂ) (hz : z ∈ (j.e k).target) (ℓ : L →ₗ[ℂ] ℂ) :
    ScalarBar (fun w => ℓ (s.val.2.2.val k w)) z
      (ℓ ⁅higgsPart P k z,s.val.2.1.val k z⁆ + s.val.1 k z * baseTerm M lam k ℓ z) := by
  obtain ⟨d,hd,hψ⟩ := (recoverSemiharmonic s).closed k z hz
  have hz' := (j.e k).open_target.mem_nhds hz
  have hq := conjugate_derivative ((hol_higgs P k ℓ).differentiableAt hz')
  have hp := hq.mul (h k z hz)
  have hc := (chern_in_frame M k z hz _ _).mp hd ℓ
  change ScalarBar (fun w => star (ℓ (s.val.1 k w • higgsPart P k w))) z
    (star (ℓ (d - ⁅M.A k z,s.val.1 k z • higgsPart P k z⁆))) at hc
  simp only [map_smul,smul_eq_mul,map_sub,lie_smul,star_mul] at hc
  have he := (barValue hc).symm.trans (barValue hp)
  have he' := congrArg star he
  simp only [star_add,star_mul,star_star] at he'
  have heq : ℓ d = s.val.1 k z * baseTerm M lam k ℓ z := by
    unfold baseTerm
    linear_combination he'
  have hh := hψ ℓ
  rw [map_add,heq] at hh
  exact hh

end FirstOrder

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
