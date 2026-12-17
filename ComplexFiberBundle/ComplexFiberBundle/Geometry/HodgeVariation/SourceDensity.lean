import ComplexFiberBundle.Geometry.HodgeVariation.GaugeDensity

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


abbrev MixedForm (J : AdjointFrames j L) := ↥(forms J (fun c => star c * c))

theorem source_isDensity (η : MixedForm J) (s : Sec J) :
    IsDensity j (fun i z => (P.reduction.pair (s.val i z) (η.val i z)).re) := by
  constructor
  · intro i z hz
    let e := Module.finBasis ℂ L
    have h (w : ℂ) : P.reduction.pair (s.val i w) (η.val i w) =
        ∑ k, e.coord k (s.val i w) * P.reduction.pair (e k) (η.val i w) := by
      conv_lhs => rw [← e.sum_repr (s.val i w)]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul,Module.Basis.coord_apply]
    simp_rw [h]
    apply Complex.continuous_re.continuousAt.comp
    apply ContDiffAt.continuousAt (n := ∞) (𝕜 := ℝ)
    apply ContDiffAt.sum
    intro k _
    exact (s.property.2.1 i z hz (e.coord k)).mul (η.property.2.1 i z hz
      (P.reduction.pair (e k)))
  · intro i k x hi hk
    dsimp only
    rw [s.property.2.2 i k x hi hk,η.property.2.2 i k x hi hk,one_smul,
      map_smul,P.reduction.transitionPair i k x hi hk,smul_eq_mul]
    have e (a : ℂ) : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]
      simpa using Complex.mul_conj' a
    dsimp only
    rw [e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

variable [CompactSpace X] [T2Space X]

def sourceTerm (η : MixedForm J) (s : Sec J) : ℝ :=
  chartIntegral j (fun i z => (P.reduction.pair (s.val i z) (η.val i z)).re)

theorem sourceTerm_add (η : MixedForm J) (s t : Sec J) :
    sourceTerm P η (s + t) = sourceTerm P η s + sourceTerm P η t := by
  unfold sourceTerm
  rw [← chartIntegral_add (source_isDensity P η s) (source_isDensity P η t)]
  congr 1
  funext i z
  change (P.reduction.pair (s.val i z + t.val i z) (η.val i z)).re = _
  rw [map_add,LinearMap.add_apply,Complex.add_re]
  rfl

theorem sourceTerm_real (η : MixedForm J) (r : ℝ) (s : Sec J) :
    sourceTerm P η ((r:ℂ) • s) = r * sourceTerm P η s := by
  unfold sourceTerm
  rw [← chartIntegral_smul (source_isDensity P η s) r]
  congr 1
  funext i z
  change (P.reduction.pair ((r:ℂ) • s.val i z) (η.val i z)).re = _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end