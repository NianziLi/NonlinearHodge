import ComplexFiberBundle.Geometry.HodgeVariation.AdjointMoment
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointMetricTrace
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

/-- A holomorphic Higgs endomorphism projects onto an infinitesimal
automorphism by taking its trace against the adjoint representation. -/
theorem traceVector_zero (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (hA : HolIntertwiner P A) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    traceVector P (A i z) = 0 := by
  classical
  let s := fun k w => if w ∈ (j.e k).target then traceVector P (A k w) else 0
  have hs (k w) (hw : w ∈ (j.e k).target) : s k w = traceVector P (A k w) := ite_eq_left hw
  have hh (k) (l : L →ₗ[ℂ] ℂ) :
      DifferentiableOn ℂ (fun w => l (s k w)) (j.e k).target := by
    refine (show DifferentiableOn ℂ (fun w => l (traceVector P (A k w))) (j.e k).target
      from fun w hw => (traceVector_hol hA k w hw l).differentiableWithinAt).congr ?_
    exact fun w hw => congrArg l (hs k w hw)
  have hsec : s ∈ forms J (fun _ => 1) := by
    refine ⟨fun _ _ hw => ite_eq_right hw,?_,?_⟩
    · intro k w hw l
      exact ((hh k l).analyticAt ((j.e k).open_target.mem_nhds hw)).contDiffAt.restrict_scalars ℝ
    · intro k m x hk hm
      rw [hs k _ ((j.e k).map_source hk), hs m _ ((j.e m).map_source hm), one_smul]
      exact traceVector_glue hA k m x hk hm
  let t : Sec J := ⟨s,hsec⟩
  have h0 : gaugeD P t = 0 := by
    apply Prod.ext
    · apply Subtype.ext
      funext k w
      by_cases hw : w ∈ (j.e k).target
      · refine dbarUnique P (gaugeD_bar P t k w hw) ?_
        intro l
        change ScalarBar (fun y => l (s k y)) w (l 0)
        rw [map_zero]
        exact ScalarBar.ofHol ((hh k l).differentiableAt ((j.e k).open_target.mem_nhds hw))
      · exact (gaugeD P t).1.property.1 k w hw
    · apply Subtype.ext
      funext k w
      by_cases hw : w ∈ (j.e k).target
      · rw [gaugeD_bracket]
        change ⁅higgsPart P k w,s k w⁆ = 0
        rw [hs k w hw, traceVector_higgs hA k w hw]
      · exact (gaugeD P t).2.property.1 k w hw
  rw [← hs i z hz]
  exact congrArg (fun t : Sec J => t.val i z) (hst t h0)

theorem trace_obstruction (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (hA : HolIntertwiner P A) (hB : HolIntertwiner P B) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (v : L) :
    LinearMap.trace ℂ L (ad ℂ L v * (A i z * B i z)) = 0 := by
  rw [← traceVector_eval P]
  have h := traceVector_zero hst (hA.comp hB) i z hz
  rw [h, map_zero, LinearMap.zero_apply]

theorem metric_ad (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (u v w : L) :
    fiberMetric P i z v ⁅u,w⁆ = fiberMetric P i z ⁅P.dag i z u,v⁆ w := by
  unfold fiberMetric
  rw [dag_bracket P i z hz, dag_square, ← lie_skew (P.dag i z v) u, map_neg, LinearMap.neg_apply]
  exact eq_neg_of_add_eq_zero_right (P.reduction.adInvariant u (P.dag i z v) w)

variable {i : ι} {z : ℂ} {R S : Module.End ℂ L}

/-- The commutator pairing is the difference of two squared norms. -/
theorem vanishing_adjoint_bracket (hz : z ∈ (j.e i).target)
    (hs : ∀ u v, fiberMetric P i z v (R u) = fiberMetric P i z (S v) u)
    (ht : ∀ v : L, LinearMap.trace ℂ L (ad ℂ L v * (R * S)) = 0)
    (y : L) (hy : ∀ u, ⁅y,R u⁆ = 0) :
    ∀ u, ⁅P.dag i z y,R u⁆ = 0 := by
  let a := ad ℂ L y
  let b := ad ℂ L (P.dag i z y)
  have ha : a * R = 0 := LinearMap.ext hy
  have htr := ht ⁅y,P.dag i z y⁆
  rw [comm_ad, sub_mul] at htr
  change LinearMap.trace ℂ L (a*b*(R*S) - b*a*(R*S)) = 0 at htr
  rw [← mul_assoc, ← mul_assoc, mul_assoc b a R, ha, mul_zero, zero_mul,
    sub_zero, LinearMap.trace_mul_comm, mul_assoc a, ← mul_assoc] at htr
  have had : ∀ u v, fiberMetric P i z v ((b * R) u) = fiberMetric P i z ((S * a) v) u := by
    intro u v
    change fiberMetric P i z v ⁅P.dag i z y,R u⁆ = fiberMetric P i z (S ⁅y,v⁆) u
    rw [metric_ad P i z hz, dag_square, hs]
  have hzero := (adjoint_trace_pos P i z hz _ _ had).2 (by rw [htr]; rfl)
  intro u
  exact LinearMap.congr_fun hzero u

theorem ad_kill_step (hz : z ∈ (j.e i).target) {y : L}
    (hy : ⁅P.dag i z y,y⁆ = 0) (v : L) (hv : ⁅y,⁅y,v⁆⁆ = 0) : ⁅y,v⁆ = 0 := by
  let w := ⁅y,v⁆
  have he : ⁅y,⁅P.dag i z y,w⁆⁆ = 0 := by
    have h := lie_lie (P.dag i z y) y w
    rw [hy, zero_lie, show ⁅y,w⁆ = 0 from hv, lie_zero, zero_sub, eq_neg_iff_add_eq_zero] at h
    exact (zero_add _).symm.trans h
  have hd : ⁅P.dag i z y,w⁆ = 0 := by
    by_contra hn
    have hp := fiberMetric_pos P i z hz _ hn
    rw [metric_ad P i z hz, dag_square, he] at hp
    simp [fiberMetric] at hp
  by_contra hn
  have hp := fiberMetric_pos P i z hz _ hn
  change 0 < (fiberMetric P i z w ⁅y,v⁆).re at hp
  rw [metric_ad P i z hz, hd] at hp
  simp [fiberMetric] at hp

theorem no_degenerate_limit (C : HitchinConnection P D) (hz : z ∈ (j.e i).target)
    (hs : ∀ u v, fiberMetric P i z v (R u) = fiberMetric P i z (S v) u)
    (ht : ∀ v : L, LinearMap.trace ℂ L (ad ℂ L v * (R * S)) = 0)
    (hc : ∀ u v, ⁅R u,R v⁆ = 0)
    (hn : ∀ u v : L, ⁅R u,⁅R u,⁅R u,v⁆⁆⁆ = 0) :
    R = 0 := by
  apply LinearMap.ext
  intro u
  have h := vanishing_adjoint_bracket hz hs ht (R u) (hc u) u
  have he (v : L) : ⁅R u,v⁆ = 0 := ad_kill_step hz h v (ad_kill_step hz h _ (hn u v))
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro v
  change P.reduction.pair (R u) v = P.reduction.pair 0 v
  simp only [C.killing, he, zero_lie]

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
