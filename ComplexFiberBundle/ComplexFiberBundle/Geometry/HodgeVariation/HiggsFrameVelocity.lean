import ComplexFiberBundle.Geometry.HodgeVariation.HiggsCoefficientEquation
import Mathlib.Tactic.LinearCombination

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
open ProductChart

variable {m : ℕ} {κ : Type*} {M : Charts S (Fin 2 → ℝ) κ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (C : Coordinates A H e D) (pr : Principal A M H) (hg : ComplexSemisimple H e)
    (h : HolomorphicPair A F U K R θ)
    (ha : HolomorphicAction F A H U K R θ) (hp : PrincipalHiggs A H e U θ)
    (hb : b ∈ U) (hn : C.Normal P (fixedTensorAt R θ b))


private theorem wirtinger {p c t : ℂ} {p' c' : ℂ}
    (h : p' - Complex.I * p + (c' + Complex.I * c) + 2 * Complex.I * t = 0) :
    p' = Complex.I * (p - 2 * (t + (2 : ℂ)⁻¹ * (c - Complex.I * c'))) := by
  linear_combination h - c' * Complex.I_mul_I

omit [IsTopologicalGroup G] [FiniteDimensional ℂ L] in
theorem coefficient_eval {f : ℂ → Z} {z : ℂ} (hd : DifferentiableAt ℝ f z)
    (ℓ : L →ₗ[ℂ] ℂ) :
    HasFDerivAt (fun u => ℓ (C.τ (f u)))
      (((C.functional ℓ).restrictScalars ℝ).comp (fderiv ℝ f z)) z :=
  ((C.functional ℓ).restrictScalars ℝ).hasFDerivAt.comp z hd.hasFDerivAt

variable (hf : C.UnitFrames)
omit [FiniteDimensional ℂ L] in
include pr hg h ha hp hb hn hf in
/-- The actual first variation in each holomorphic principal frame
satisfies the local Dolbeault equation using the normalization Φ/(2i).
The derivative of the Higgs coefficient includes the forced variation
of type on the original real tangent bundle. -/
theorem velocity_equation (v : Fin m → ℂ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    let W := C.readJ R b v i
    let ψ := C.readΦ P R θ b v i
    (∀ (a : ℂ) (y : Z),
      variation (R (C.idx i)) b v (axis H e z) (a,y) = (star a) • W z ∧
      C.τ (variation (θ (C.idx i)) b v (axis H e z) (a,y)) =
        a • C.τ (ψ z) + (star a) • ((W z).1 • higgsPart P i z)) ∧
    ∃ d : L,
      DzAt (fun u => (W u).1 • higgsPart P i u) z d ∧
      DbarAt (fun u => C.τ (ψ u)) z (⁅higgsPart P i z,C.τ (W z).2⁆ + d) := by
  intro W ψ
  let c := C.correction P R b v i
  have ht (u : ℂ) : C.τ (c u) = (W u).1 • higgsPart P i u := by
    change C.τ ((W u).1 • ((2 * Complex.I)⁻¹ • C.τ.symm (fullHiggs P i u))) = _
    rw [map_smul,map_smul,LinearEquiv.apply_symm_apply,
      show fullHiggs P i u = (2 * Complex.I) • higgsPart P i u from rfl,
      inv_smul_smul₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  constructor
  · intro a y
    obtain ⟨he,hf'⟩ := C.components pr hg h ha hp hb hn hf v i z hz a y
    refine ⟨he,?_⟩
    rw [hf',map_add,map_smul,map_smul,← ht]
  obtain ⟨h₁,h₂⟩ := C.coefficient_smooth hg h hb hn v i z hz
  let Dp := fderiv ℝ ψ z
  let Dc := fderiv ℝ c z
  refine ⟨C.τ ((2 : ℂ)⁻¹ • (Dc 1 - Complex.I • Dc Complex.I)),?_,?_⟩
  · intro ℓ
    have dh := C.coefficient_eval (f := c) (h₁.differentiableAt (by simp)) ℓ
    have he : (fun u => (W u).1 • higgsPart P i u) = fun u => C.τ (c u) :=
      funext fun u => (ht u).symm
    rw [he]
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp
      (f := fun u => ℓ (C.τ (c u))) z dh
    refine ⟨_,hc,?_⟩
    change star (ℓ (C.τ (Dc Complex.I))) = Complex.I * (star (ℓ (C.τ (Dc 1))) -
      2 * star (ℓ (C.τ ((2 : ℂ)⁻¹ • (Dc 1 - Complex.I • Dc Complex.I)))))
    have hi : star Complex.I = -Complex.I := Complex.conj_I
    simp only [map_smul,map_sub,smul_eq_mul,star_mul,star_inv₀,star_ofNat,star_sub,hi]
    linear_combination (star (ℓ (C.τ (Dc Complex.I)))) * Complex.I_mul_I
  · intro ℓ
    have dh := C.coefficient_eval (f := ψ) (h₂.differentiableAt (by simp)) ℓ
    refine ⟨_,dh,?_⟩
    change ℓ (C.τ (Dp Complex.I)) = Complex.I * (ℓ (C.τ (Dp 1)) -
      2 * ℓ (⁅higgsPart P i z,C.τ (W z).2⁆ + C.τ ((2 : ℂ)⁻¹ • (Dc 1 - Complex.I • Dc Complex.I))))
    simp only [map_add,map_smul,map_sub,smul_eq_mul]
    apply wirtinger
    have he := C.coefficient_equation pr hg h ha hp hb hn hf v i z hz
    have he' := congrArg (fun t : Z => ℓ (C.τ t)) he
    rw [map_add C.τ,C.bracket,coefficient,LinearEquiv.apply_symm_apply,
      show fullHiggs P i z = (2 * Complex.I) • higgsPart P i z from rfl,smul_lie] at he'
    simp only [map_add,map_smul,map_sub,map_zero,smul_eq_mul] at he'
    exact he'

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
