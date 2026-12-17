import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

/-- A global holomorphic endomorphism of the adjoint Higgs bundle.
Invertibility and preservation of the bracket are not imposed here. -/
structure HolIntertwiner (P : HiggsData J) (A : ι → ℂ → L →ₗ[ℂ] L) : Prop where
  hol : ∀ i z, z ∈ (j.e i).target → ∀ (u : L) (l : L →ₗ[ℂ] ℂ),
    DifferentiableAt ℂ (fun w => l (A i w u)) z
  glue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source → ∀ u : L,
    A i (j.e i x) (J.g i k x u) = J.g i k x (A k (j.e k x) u)
  higgs : ∀ i z, z ∈ (j.e i).target → ∀ u : L,
    A i z ⁅higgsPart P i z,u⁆ = ⁅higgsPart P i z, A i z u⁆

omit [FiniteDimensional ℂ L] in
theorem HolIntertwiner.id (P : HiggsData J) :
    HolIntertwiner P (fun _ _ => LinearMap.id) :=
  ⟨fun _ _ _ _ _ => differentiableAt_const _, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

variable {A B : ι → ℂ → Module.End ℂ L}

theorem HolIntertwiner.comp (hA : HolIntertwiner P A) (hB : HolIntertwiner P B) :
    HolIntertwiner P (fun i z => A i z * B i z) := by
  constructor
  · intro i z hz u l
    let b := Module.finBasis ℂ L
    have he (w) : l ((A i w * B i w) u) =
        ∑ k, (b.coord k (B i w u)) * l (A i w (b k)) := by
      rw [mul_apply_eq_comp]
      calc
        _ = l (A i w (∑ k, b.coord k (B i w u) • b k)) := by
          simp only [Module.Basis.coord_apply, b.sum_repr]
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
    simp_rw [he]
    exact DifferentiableAt.fun_sum fun k _ =>
      (hB.hol i z hz u (b.coord k)).mul (hA.hol i z hz (b k) l)
  · intro i k x hi hk u
    simp only [mul_apply_eq_comp, hB.glue i k x hi hk, hA.glue i k x hi hk]
  · intro i z hz u
    simp only [mul_apply_eq_comp, hB.higgs i z hz, hA.higgs i z hz]


end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
