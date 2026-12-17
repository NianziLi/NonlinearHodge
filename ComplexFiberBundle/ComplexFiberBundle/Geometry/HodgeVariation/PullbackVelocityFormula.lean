import ComplexFiberBundle.Geometry.HodgeVariation.OrbitAxisForm
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)

open CompactJet Exponential.UnitSection

theorem difference_of_bar_velocity {f : ℂ → ℂ} {z u m n : ℂ}
    (hu : ScalarBar f z u) (h : m + (-Complex.I)*u = Complex.I*u + n) :
    Complex.I * fderiv ℝ f z 1 - fderiv ℝ f z Complex.I = m - n := by
  obtain ⟨d,hd,hi⟩ := hu
  rw [hd.fderiv,hi]
  linear_combination -h

private theorem real_velocity_of_wirtinger {f : ℂ → ℂ} {z a b : ℂ}
    (ha : ScalarBar f z a) (hb : ScalarBar (fun w => star (f w)) z (star b)) :
    fderiv ℝ f z 1 = a + b := by
  obtain ⟨A,dA,hA⟩ := ha
  obtain ⟨B,dB,hB⟩ := hb
  have e := dB.unique (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (f := f) z dA)
  rw [e] at hB
  change star (A Complex.I) = Complex.I * (star (A 1) - 2 * star b) at hB
  have hc := congrArg star hB
  simp only [star_mul,star_sub,star_star,show star (2:ℂ) = 2 by simp,
    show star Complex.I = -Complex.I from Complex.conj_I] at hc
  have h : Complex.I * (A 1 - 2 * a) = Complex.I * (2 * b - A 1) := by
    rw [← hA,hc]
    ring
  have he := mul_left_cancel₀ Complex.I_ne_zero h
  rw [dA.fderiv]
  linear_combination he / 2

/-- Reassemble the two derivatives of the contracted Higgs field. The
type equation gives precisely the term removed by the axis reading. -/
theorem higgs_of_pullback_velocity {i : ι} {z : ℂ} {m n : BeltramiRep j}
    {W : ℂ → ℂ} {r v w : L} (h : PullsHiggs P i z m n W r v w) (ℓ : L →ₗ[ℂ] ℂ) :
    fderiv ℝ (fun u => ℓ (W u • fullHiggs P i u)) z 1 +
      ℓ ⁅fullHiggs P i z,r⁆ - ℓ ((m.v i z - n.v i z) • higgsPart P i z) = ℓ (v - w) := by
  obtain ⟨y,y',a,b,hy,hy',ha,hb,he,hv⟩ := h
  have ht : (m.v i z - n.v i z) • higgsPart P i z = a := by
    rw [sub_smul]
    change beltramiHiggs P m i z - beltramiHiggs P n i z = a
    rw [← (type_variation_iff P m i z y).mp hy,← (type_variation_iff P n i z y').mp hy',
      he,add_sub_cancel_right]
  rw [real_velocity_of_wirtinger (ha ℓ) (hb ℓ),ht,hv,add_sub_cancel_right,map_add]
  abel

omit [FiniteDimensional ℂ L] in
theorem eq_of_all_evaluations (P : HiggsData J) {x y : L}
    (h : ∀ ℓ : L →ₗ[ℂ] ℂ, ℓ x = ℓ y) : x = y := by
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro v
  rw [P.reduction.symmetric x v,P.reduction.symmetric y v]
  exact h (P.reduction.pair v)

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
