import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift

namespace ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}
    {B : ι → ℂ → L}

open private barValue vectorBarSum barTimesVector from
  ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
open private bar_comp_hol from ComplexFiberBundle.Geometry.Energy.GlobalBeltramiPairing

private theorem scalar_bar_star {f : ℂ → ℂ} {z a : ℂ} (h : HasDerivAt f a z) :
    ScalarBar (fun w => conj (f w)) z (conj a) := by
  have hf := h.hasFDerivAt.restrictScalars ℝ
  refine ⟨_,Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf,?_⟩
  change conj (Complex.I * a) = Complex.I * (conj (1 * a) - 2 * conj a)
  rw [map_mul,Complex.conj_I,one_mul]
  ring

private theorem metric_dz
    (metric : ∀ i z, z ∈ (j.e i).target → ∀ y : L, ChernAt P i (fun _ => y) z ⁅B i z,y⁆)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) {f : ℂ → L} {d : L}
    (h : DzAt f z d) : ChernAt P i f z (d + ⁅B i z,f z⁆) := by
  let e := Module.finBasis ℂ L
  let R : L →ₗ[ℂ] L := LieAlgebra.ad ℂ L (B i z)
  have expandDag (v : L) (w : ℂ) :
      (∑ k, (starRingEnd ℂ) (e.coord k v) • P.dag i w (e k)) =
        P.dag i w v := by
    have he := congrArg (P.dag i w) (e.sum_repr v)
    simp only [map_sum, map_smulₛₗ] at he
    exact he
  have expandR (v : L) :
      (∑ k, (starRingEnd ℂ) (e.coord k v) • P.dag i z (R (e k))) =
        P.dag i z (R v) := by
    have he := congrArg (P.dag i z) (congrArg R (e.sum_repr v))
    simp only [map_sum, map_smul, map_smulₛₗ] at he
    exact he
  have hs := vectorBarSum Finset.univ
    (fun k w => (starRingEnd ℂ) (e.coord k (f w)) • P.dag i w (e k)) z
    (fun k => (starRingEnd ℂ) (e.coord k d) • P.dag i z (e k) +
      (starRingEnd ℂ) (e.coord k (f z)) • P.dag i z (R (e k)))
    (fun k => barTimesVector (h (e.coord k)) (metric i z hz (e k)))
  simp only [Finset.sum_add_distrib, expandDag, expandR] at hs
  unfold ChernAt
  rw [map_add]
  exact hs

/-- Differentiate the equality of the two metric pairings on a full
neighbourhood. The section in the right argument is holomorphic. -/
private theorem metric_transition {i k : ι} {x : X}
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source)
    (u a b : L)
    (ha : ChernAt P i (fun z => J.g i k ((j.e i).symm z) u) (j.e i x) a)
    (hb : ChernAt P k (fun _ => u) (j.e k x) b) :
    a = j.jac i k x • J.g i k x b := by
  let t := fun z => j.e k ((j.e i).symm z)
  have ht : DifferentiableAt ℂ t (j.e i x) := j.compatible i k x hi hk
  have et : t (j.e i x) = j.e k x := congrArg (j.e k) ((j.e i).left_inv hi)
  apply (P.dag i (j.e i x)).injective
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := (J.g i k x).surjective y
  let F := fun z => fiberMetric P i z (J.g i k ((j.e i).symm z) u)
    (J.g i k ((j.e i).symm z) v)
  let H := fun z => fiberMetric P k z u v
  have he : F =ᶠ[𝓝 (j.e i x)] H ∘ t := by
    have hm : (j.e i).symm (j.e i x) ∈ (j.e k).source := by
      rwa [(j.e i).left_inv hi]
    filter_upwards [(j.e i).open_target.mem_nhds ((j.e i).map_source hi),
      ((j.e i).symm.continuousAt ((j.e i).map_source hi))
        ((j.e k).open_source.mem_nhds hm)] with z hz hz'
    have h := fiberMetric_glue P i k ((j.e i).symm z) ((j.e i).map_target hz) hz' u v
    rw [(j.e i).right_inv hz] at h
    exact h
  have hu := DbarAt.pair P.reduction.pair.toLinearMap ha (J.hol i k x hi hk v)
  have hF : delBar F (j.e i x) = fiberMetric P i (j.e i x) a (J.g i k x v) := by
    have h := barValue hu
    change delBar F (j.e i x) = fiberMetric P i (j.e i x) a
      (J.g i k ((j.e i).symm (j.e i x)) v) at h
    rwa [(j.e i).left_inv hi] at h
  have hv := DbarAt.pair P.reduction.pair.toLinearMap hb
    (show HolAt (fun _ => v) (j.e k x) from fun _ => differentiableAt_const _)
  have hH : delBar H (j.e k x) = fiberMetric P k (j.e k x) b v := barValue hv
  have dh : DifferentiableAt ℝ H (t (j.e i x)) := by
    rw [et]
    exact hv.choose_spec.1.differentiableAt
  have hfg : delBar F (j.e i x) = delBar (H ∘ t) (j.e i x) := by
    unfold delBar
    rw [he.fderiv_eq]
  rw [hF,bar_comp_hol ht dh,et,hH] at hfg
  change fiberMetric P i (j.e i x) a (J.g i k x v) = _
  rw [hfg,map_smulₛₗ,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact congrArg (fun q => conj (j.jac i k x) * q)
    (fiberMetric_glue P i k x hi hk b v).symm

/-- Metric compatibility on constants already forces precisely the
inhomogeneous Chern transformation law with the given principal jet. -/
theorem metric_glue
    (kill : ∀ u v : L, P.reduction.pair u v =
      ∑ k, (Module.finBasis ℂ L).coord k ⁅u, ⁅v, (Module.finBasis ℂ L) k⁆⁆)
    (metric : ∀ i z, z ∈ (j.e i).target → ∀ y : L,
      ChernAt P i (fun _ => y) z ⁅B i z, y⁆) :
    ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      D.delta i k x + B i (j.e i x) = j.jac i k x • J.g i k x (B k (j.e k x)) := by
  intro i k x hi hk
  have h (y : L) : ⁅D.delta i k x + B i (j.e i x),y⁆ =
      ⁅j.jac i k x • J.g i k x (B k (j.e k x)),y⁆ := by
    obtain ⟨u,rfl⟩ := (J.g i k x).surjective y
    have hz : DzAt (fun z => J.g i k ((j.e i).symm z) u) (j.e i x)
        ⁅D.delta i k x,J.g i k x u⁆ := fun l =>
      scalar_bar_star (D.derivative i k x hi hk u l)
    have ha := metric_dz metric i _ ((j.e i).map_source hi) hz
    have hb := metric k _ ((j.e k).map_source hk) u
    have he := metric_transition hi hk u _ _ ha hb
    rw [(j.e i).left_inv hi,J.bracket i k x hi hk] at he
    rw [add_lie,smul_lie]
    exact he
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro y
  rw [kill,kill]
  exact Finset.sum_congr rfl fun r _ =>
    congrArg ((Module.finBasis ℂ L).coord r) (h ⁅y,(Module.finBasis ℂ L) r⁆)

end ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
end
