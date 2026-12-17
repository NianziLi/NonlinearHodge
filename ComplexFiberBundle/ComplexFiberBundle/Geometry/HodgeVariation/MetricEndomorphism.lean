import ComplexFiberBundle.Geometry.HodgeVariation.AdjointIntertwiner
import Mathlib.LinearAlgebra.Trace

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

/-- Metric adjoint in a holomorphic frame. -/
def fiberAdjoint (P : HiggsData J) (i : ι) (z : ℂ) (A : Module.End ℂ L) : Module.End ℂ L where
  toFun v := P.dag i z (P.reduction.pair.symm ((fiberMetric P i z v).comp A))
  map_add' u v := by simp [fiberMetric,LinearMap.add_comp]
  map_smul' c v := by simp [fiberMetric,map_smulₛₗ,LinearMap.smul_comp]

theorem fiberAdjoint_spec (P : HiggsData J) (i : ι) (z : ℂ) (A : Module.End ℂ L)
    (u v : L) : fiberMetric P i z v (A u) = fiberMetric P i z (fiberAdjoint P i z A v) u := by
  simp [fiberAdjoint,fiberMetric,dag_square]

theorem fiberMetric_ext (P : HiggsData J) (i : ι) (z : ℂ) {u v : L}
    (h : ∀ t, fiberMetric P i z u t = fiberMetric P i z v t) : u = v :=
  (P.dag i z).injective (P.reduction.pair.injective (LinearMap.ext h))

theorem fiberAdjoint_unique (P : HiggsData J) (i : ι) (z : ℂ) (A B : Module.End ℂ L)
    (h : ∀ u v, fiberMetric P i z v (A u) = fiberMetric P i z (B v) u) :
    fiberAdjoint P i z A = B := by
  exact LinearMap.ext fun v => fiberMetric_ext P i z
    fun u => (fiberAdjoint_spec P i z A u v).symm.trans (h u v)

theorem fiberAdjoint_involutive (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (A : Module.End ℂ L) : fiberAdjoint P i z (fiberAdjoint P i z A) = A := by
  apply fiberAdjoint_unique
  intro u v
  rw [fiberMetric_symm P i z hz v, fiberMetric_symm P i z hz (A v),fiberAdjoint_spec]

theorem fiberAdjoint_mul (P : HiggsData J) (i : ι) (z : ℂ) (A B : Module.End ℂ L) :
    fiberAdjoint P i z (A * B) = fiberAdjoint P i z B * fiberAdjoint P i z A := by
  apply fiberAdjoint_unique
  intro u v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, fiberAdjoint_spec, fiberAdjoint_spec]

theorem fiberAdjoint_sub (P : HiggsData J) (i : ι) (z : ℂ) (A B : Module.End ℂ L) :
    fiberAdjoint P i z (A - B) = fiberAdjoint P i z A - fiberAdjoint P i z B := by
  apply fiberAdjoint_unique
  intro u v
  rw [LinearMap.sub_apply, map_sub, fiberAdjoint_spec, fiberAdjoint_spec]
  simp only [fiberMetric, LinearMap.sub_apply,map_sub]

theorem fiberAdjoint_ad (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (u : L) : fiberAdjoint P i z (ad ℂ L u) = ad ℂ L (P.dag i z u) := by
  apply fiberAdjoint_unique
  intro v w
  change P.reduction.pair (P.dag i z w) ⁅u,v⁆ =
    P.reduction.pair (P.dag i z ⁅P.dag i z u,w⁆) v
  rw [dag_bracket P i z hz,dag_square, ← lie_skew (P.dag i z w),map_neg,LinearMap.neg_apply]
  exact eq_neg_of_add_eq_zero_right (P.reduction.adInvariant u (P.dag i z w) v)

theorem fiberAdjoint_zero (P : HiggsData J) (i : ι) (z : ℂ) : fiberAdjoint P i z 0 = 0 := by
  apply fiberAdjoint_unique
  simp [fiberMetric]

variable {A : ι → ℂ → Module.End ℂ L}

theorem HolIntertwiner.adjoint_glue (h : HolIntertwiner P A)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (v : L) :
    fiberAdjoint P i (j.e i x) (A i (j.e i x)) (J.g i k x v) =
      J.g i k x (fiberAdjoint P k (j.e k x) (A k (j.e k x)) v) := by
  apply fiberMetric_ext P i (j.e i x)
  intro u
  obtain ⟨w, rfl⟩ := (J.g i k x).surjective u
  rw [← fiberAdjoint_spec,h.glue i k x hi hk,fiberMetric_glue P i k x hi hk,
    fiberMetric_glue P i k x hi hk,fiberAdjoint_spec]

theorem HolIntertwiner.metric_trace_glue (h : HolIntertwiner P A)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    LinearMap.trace ℂ L (fiberAdjoint P i (j.e i x) (A i (j.e i x)) * A i (j.e i x)) =
    LinearMap.trace ℂ L (fiberAdjoint P k (j.e k x) (A k (j.e k x)) * A k (j.e k x)) := by
  let e : L ≃ₗ[ℂ] L := J.g i k x
  rw [← LinearMap.trace_conj' (fiberAdjoint P k (j.e k x) (A k (j.e k x)) * A k (j.e k x)) e]
  congr 1
  apply LinearMap.ext
  intro u
  obtain ⟨w, rfl⟩ := e.surjective u
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,mul_apply_eq_comp]
  unfold e
  rw [h.glue i k x hi hk,h.adjoint_glue i k x hi hk]

private theorem double_commutator {M : Type*} [Ring M] (a q s : M) (h : a*q = q*a) :
    (q*s-s*q)*a - a*(q*s-s*q) = q*(s*a-a*s) - (s*a-a*s)*q := by
  simp only [mul_sub,sub_mul,mul_assoc,h]
  rw [← mul_assoc a q s,h,mul_assoc]
  abel

/-- The curvature term in the Bochner identity is a squared norm
because the endomorphism intertwines the Higgs operators. -/
theorem curvature_trace (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (a : Module.End ℂ L) (q : L) (ha : a * ad ℂ L q = ad ℂ L q * a) :
    let s := ad ℂ L (P.dag i z q)
    let r := ad ℂ L ⁅q,P.dag i z q⁆
    let t := s*a-a*s
    LinearMap.trace ℂ L (fiberAdjoint P i z a * (r*a-a*r)) =
      LinearMap.trace ℂ L (fiberAdjoint P i z t * t) := by
  intro s r t
  have hr : r = ad ℂ L q * s - s * ad ℂ L q := by
    apply LinearMap.ext
    intro u
    change ⁅⁅q,P.dag i z q⁆,u⁆ = ⁅q,⁅P.dag i z q,u⁆⁆ - ⁅P.dag i z q,⁅q,u⁆⁆
    rw [leibniz_lie,add_sub_cancel_right]
  rw [hr,double_commutator a _ _ ha]
  change LinearMap.trace ℂ L (fiberAdjoint P i z a * (ad ℂ L q * t - t * ad ℂ L q)) = _
  have ht : fiberAdjoint P i z t =
      fiberAdjoint P i z a * ad ℂ L q - ad ℂ L q * fiberAdjoint P i z a := by
    unfold t s
    rw [fiberAdjoint_sub,fiberAdjoint_mul,fiberAdjoint_mul,
      fiberAdjoint_ad P i z hz,dag_square]
  let b := fiberAdjoint P i z a
  let y := ad ℂ L q
  rw [ht,mul_sub b (y*t) (t*y),sub_mul (b*y) (y*b) t,map_sub,map_sub,
    ← mul_assoc b y t,← mul_assoc b t y,LinearMap.trace_mul_comm ℂ (b * t),mul_assoc y b t]

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
