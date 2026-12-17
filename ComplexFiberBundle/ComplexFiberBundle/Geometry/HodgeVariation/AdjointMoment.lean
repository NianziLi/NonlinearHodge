import ComplexFiberBundle.Geometry.HodgeVariation.AdjointIntertwiner
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.CauchyIntegral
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

open LinearizedHodge

variable {A B : ι → ℂ → Module.End ℂ L}

theorem trace_coords (R : Module.End ℂ L) :
    LinearMap.trace ℂ L R =
      ∑ k, (Module.finBasis ℂ L).coord k (R ((Module.finBasis ℂ L) k)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ L)]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

theorem pair_trace (C : HitchinConnection P D) (u v : L) :
    P.reduction.pair u v = LinearMap.trace ℂ L (ad ℂ L u * ad ℂ L v) := by
  rw [C.killing, trace_coords]
  rfl

theorem automorphism_pair (C : HitchinConnection P D) (R : L ≃ₗ[ℂ] L)
    (hR : ∀ u v, R ⁅u,v⁆ = ⁅R u,R v⁆) (u v : L) :
    P.reduction.pair (R u) (R v) = P.reduction.pair u v := by
  rw [pair_trace C, pair_trace C]
  have h : ad ℂ L (R u) * ad ℂ L (R v) = R.conj (ad ℂ L u * ad ℂ L v) := by
    apply LinearMap.ext
    intro w
    obtain ⟨x,rfl⟩ := R.surjective w
    change ⁅R u, ⁅R v, R x⁆⁆ = R ⁅u, ⁅v, R.symm (R x)⁆⁆
    rw [R.symm_apply_apply, hR, hR]
  rw [h, LinearMap.trace_conj']

/-- Projection of an endomorphism onto the adjoint Lie algebra by the
Killing form. This construction uses no choice of a moving basis. -/
def traceVector (P : HiggsData J) (R : Module.End ℂ L) : L :=
  P.reduction.pair.symm
    { toFun := fun u => LinearMap.trace ℂ L (ad ℂ L u * R)
      map_add' := by intro x y; rw [map_add, add_mul, map_add]
      map_smul' := by intro a x; rw [map_smul, smul_mul_assoc, map_smul]; rfl }

omit [FiniteDimensional ℂ L] in
theorem traceVector_eval (P : HiggsData J) (R : Module.End ℂ L) (v : L) :
    P.reduction.pair (traceVector P R) v = LinearMap.trace ℂ L (ad ℂ L v * R) := by
  rw [traceVector, LinearEquiv.apply_symm_apply]
  rfl

omit [FiniteDimensional ℂ L] in
theorem traceVector_glue (hA : HolIntertwiner P A) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    traceVector P (A i (j.e i x)) = J.g i k x (traceVector P (A k (j.e k x))) := by
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (J.g i k x).surjective v
  rw [P.reduction.transitionPair i k x hi hk, traceVector_eval, traceVector_eval]
  have he : ad ℂ L (J.g i k x u) * A i (j.e i x) =
      (J.g i k x).conj (ad ℂ L u * A k (j.e k x)) := by
    apply LinearMap.ext
    intro v
    obtain ⟨v,rfl⟩ := (J.g i k x).surjective v
    change ⁅J.g i k x u,A i (j.e i x) (J.g i k x v)⁆ =
      J.g i k x ⁅u,A k (j.e k x) ((J.g i k x).symm (J.g i k x v))⁆
    rw [LinearEquiv.symm_apply_apply, hA.glue i k x hi hk, J.bracket i k x hi hk]
  rw [he, LinearMap.trace_conj']

theorem traceVector_hol (hA : HolIntertwiner P A) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :
    DifferentiableAt ℂ (fun w => l (traceVector P (A i w))) z := by
  obtain ⟨v,rfl⟩ := P.reduction.pair.surjective l
  simp_rw [P.reduction.symmetric v, traceVector_eval, trace_coords]
  exact DifferentiableAt.fun_sum fun k _ =>
    hA.hol i z hz ((Module.finBasis ℂ L) k)
      (((Module.finBasis ℂ L).coord k).comp (ad ℂ L v))

omit [FiniteDimensional ℂ L] in
theorem comm_ad (x y : L) :
    ad ℂ L ⁅x,y⁆ = ad ℂ L x * ad ℂ L y - ad ℂ L y * ad ℂ L x := by
  ext u
  exact lie_lie x y u

omit [FiniteDimensional ℂ L] in
theorem traceVector_higgs (hA : HolIntertwiner P A) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    ⁅higgsPart P i z,traceVector P (A i z)⁆ = 0 := by
  let q := higgsPart P i z
  have he : A i z * ad ℂ L q = ad ℂ L q * A i z :=
    LinearMap.ext (hA.higgs i z hz)
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro v
  rw [map_zero, LinearMap.zero_apply]
  have h := P.reduction.adInvariant q (traceVector P (A i z)) v
  rw [traceVector_eval, comm_ad, sub_mul, map_sub] at h
  have ht : LinearMap.trace ℂ L (ad ℂ L q * ad ℂ L v * A i z) =
      LinearMap.trace ℂ L (ad ℂ L v * ad ℂ L q * A i z) := by
    rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc, he, mul_assoc]
  rw [ht,sub_self,add_zero] at h
  exact h

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
