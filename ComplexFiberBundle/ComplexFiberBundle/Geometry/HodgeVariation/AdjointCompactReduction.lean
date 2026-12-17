import ComplexFiberBundle.Geometry.HodgeVariation.AdjointVanishing
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointLimit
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

variable {i : ι} {z : ℂ} {R S : Module.End ℂ L}

theorem ad_inj (C : HitchinConnection P D) {u v : L} (he : ∀ w : L, ⁅u,w⁆ = ⁅v,w⁆) :
    u = v := by
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro y
  rw [C.killing, C.killing]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (he _)

theorem automorphism_higgs (C : HitchinConnection P D) {A : ι → ℂ → Module.End ℂ L}
    (hA : HolIntertwiner P A) (hz : z ∈ (j.e i).target)
    (hi : Function.Bijective (A i z))
    (hl : ∀ u v, A i z ⁅u,v⁆ = ⁅A i z u,A i z v⁆) :
    A i z (higgsPart P i z) = higgsPart P i z := by
  apply ad_inj C
  intro w
  obtain ⟨u,rfl⟩ := hi.2 w
  rw [← hl, hA.higgs i z hz]

theorem adjoint_inverse_dag (C : HitchinConnection P D)
    (hs : ∀ u v, fiberMetric P i z v (R u) = fiberMetric P i z (S v) u)
    (hi : Function.Bijective R) (hl : ∀ u v, R ⁅u,v⁆ = ⁅R u,R v⁆) (v : L) :
    S (P.dag i z (R v)) = P.dag i z v := by
  apply (P.dag i z).injective
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro u
  have h := hs u (P.dag i z (R v))
  unfold fiberMetric at h
  rw [dag_square] at h
  rw [← h, dag_square]
  exact automorphism_pair C (LinearEquiv.ofBijective R hi) hl v u

theorem adjoint_preserves_lie (C : HitchinConnection P D)
    (hz : z ∈ (j.e i).target)
    (hs : ∀ u v, fiberMetric P i z v (R u) = fiberMetric P i z (S v) u)
    (hi : Function.Bijective R) (hl : ∀ u v, R ⁅u,v⁆ = ⁅R u,R v⁆) (u v : L) :
    S ⁅u,v⁆ = ⁅S u,S v⁆ := by
  obtain ⟨a,rfl⟩ := (P.dag i z).surjective u
  obtain ⟨b,rfl⟩ := (P.dag i z).surjective v
  obtain ⟨x,rfl⟩ := hi.2 a
  obtain ⟨y,rfl⟩ := hi.2 b
  rw [← dag_bracket P i z hz, ← hl]
  rw [adjoint_inverse_dag C hs hi hl, adjoint_inverse_dag C hs hi hl,
    adjoint_inverse_dag C hs hi hl, dag_bracket P i z hz]

/-- Vanishing of every trace pairing against infinitesimal gauge
directions forces an invertible Lie intertwiner to preserve the compact
reduction. The argument does not require a classification of stabilizers. -/
theorem automorphism_dag (C : HitchinConnection P D)
    (hz : z ∈ (j.e i).target)
    (hs : ∀ u v, fiberMetric P i z v (R u) = fiberMetric P i z (S v) u)
    (ht : ∀ v : L, LinearMap.trace ℂ L (ad ℂ L v * (R * S)) = 0)
    (hi : Function.Bijective R) (hl : ∀ u v, R ⁅u,v⁆ = ⁅R u,R v⁆) (v : L) :
    R (P.dag i z v) = P.dag i z (R v) := by
  have hsr := adjoint_preserves_lie C hz hs hi hl
  let T := R * S
  have he (y : L) : T * ad ℂ L y = ad ℂ L (T y) * T := by
    apply LinearMap.ext
    intro w
    change R (S ⁅y,w⁆) = ⁅R (S y),R (S w)⁆
    rw [hsr, hl]
  have hd (y : L) : T y = y := by
    let d := T y - y
    let a := ad ℂ L d
    let b := ad ℂ L (P.dag i z d)
    have htr := ht ⁅y,P.dag i z d⁆
    rw [comm_ad, sub_mul, map_sub] at htr
    change LinearMap.trace ℂ L (ad ℂ L y * b * T) -
      LinearMap.trace ℂ L (b * ad ℂ L y * T) = 0 at htr
    rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc, he y, ← mul_assoc,
      ← map_sub, ← sub_mul, ← mul_sub, ← map_sub] at htr
    have ha : ∀ u w, fiberMetric P i z w ((a * R) u) =
        fiberMetric P i z ((S * b) w) u := by
      intro u w
      change fiberMetric P i z w ⁅d,R u⁆ = fiberMetric P i z (S ⁅P.dag i z d,w⁆) u
      rw [metric_ad P i z hz,hs]
    have htr' : LinearMap.trace ℂ L ((S*b)*(a*R)) = 0 := by
      rw [mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc b a, mul_assoc (b*a)]
      exact htr
    have hzero := (adjoint_trace_pos P i z hz _ _ ha).2 (by rw [htr']; rfl)
    apply ad_inj C
    intro w
    obtain ⟨u,rfl⟩ := hi.2 w
    have h : ⁅T y-y,R u⁆ = 0 := LinearMap.congr_fun hzero u
    rwa [sub_lie,sub_eq_zero] at h
  have h := hd (P.dag i z (R v))
  change R (S (P.dag i z (R v))) = _ at h
  rwa [adjoint_inverse_dag C hs hi hl] at h

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
