import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCoordinateNorm

noncomputable section
open Filter Set
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

set_option maxHeartbeats 2400000

/-- A real symmetric form on complex vector spaces, with only the
real scalar rule needed by the variational calculation. -/
structure PositivePair {V : Type*} [AddCommGroup V] [Module ℂ V] (G : V → V → ℝ) : Prop where
  add : ∀ u v w, G (u+v) w = G u w + G v w
  smul : ∀ (a : ℝ) u v, G ((a:ℂ) • u) v = a * G u v
  symm : ∀ u v, G u v = G v u
  nonneg : ∀ u, 0 ≤ G u u

namespace PositivePair
variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {G : V → V → ℝ} (B : PositivePair G)
include B

theorem sub (u v w : V) : G (u-v) w = G u w - G v w :=
  eq_sub_iff_add_eq.mpr ((B.add _ _ _).symm.trans (by rw [sub_add_cancel]))

theorem affine (r t : V) (c : ℝ) :
    G (r - (c:ℂ) • t) (r - (c:ℂ) • t) =
      G r r - 2 * c * G t r + c^2 * G t t := by
  rw [B.sub,B.smul,B.symm r (r - _),B.sub,B.smul,B.symm t (r - _),B.sub,B.smul,B.symm r t]
  ring

theorem parallelogram (r t : V) :
    G (r-t) (r-t) + 4 * G (((2:ℂ)⁻¹) • (r+t)) (((2:ℂ)⁻¹) • (r+t)) =
      2 * (G r r + G t t) := by
  have hs (v w : V) : G ((2:ℂ)⁻¹ • v) w = (2:ℝ)⁻¹ * G v w := by
    simpa using B.smul ((2:ℝ)⁻¹) v w
  rw [hs,B.symm (r+t),hs,B.add,B.symm r (r+t),B.add,B.symm t (r+t),B.add,
    B.sub,B.symm r (r-t),B.sub,B.symm t (r-t),B.sub]
  ring

/-- A minimizing sequence with a prescribed geometric rate. The
residuals become orthogonal to every smooth variation. -/
theorem approximate (D : E →ₗ[ℂ] V) (w : V) :
    ∃ s : ℕ → E,
      (∀ n m, G (D (s n - s m)) (D (s n - s m)) ≤
        2 * (((1/2:ℝ)^n)^4 + ((1/2:ℝ)^m)^4)) ∧
      ∀ t, Tendsto (fun n => G (D t) (w - D (s n))) atTop (𝓝 0) := by
  let R := fun s => w - D s
  let H := fun s => G (R s) (R s)
  let a := sInf (range H)
  have hne : (range H).Nonempty := range_nonempty _
  have hb : BddBelow (range H) := ⟨0,by rintro _ ⟨s,rfl⟩; exact B.nonneg _⟩
  have hl (s) : a ≤ G (R s) (R s) := csInf_le hb (mem_range_self s)
  have hs (n : ℕ) : ∃ s, G (R s) (R s) < a + ((1/2:ℝ)^n)^4 := by
    have ha : a < a + ((1/2:ℝ)^n)^4 := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_,⟨s,rfl⟩,h⟩ := exists_lt_of_csInf_lt hne ha
    exact ⟨s,h⟩
  choose s h using hs
  refine ⟨s,?_,?_⟩
  · intro n m
    have ha : R (s m) - R (s n) = D (s n - s m) := by
      simp only [R,map_sub]
      abel
    have hi : R ((2:ℂ)⁻¹ • (s m + s n)) = (2:ℂ)⁻¹ • (R (s m) + R (s n)) := by
      simp only [R,map_smul,map_add]
      module
    have hi' := hl ((2:ℂ)⁻¹ • (s m + s n))
    rw [hi] at hi'
    rw [← ha]
    linarith only [B.parallelogram (R (s m)) (R (s n)),hi',h m,h n]
  · intro t
    let k := G (D t) (D t) + 1
    have hk : 0 < k := add_pos_of_nonneg_of_pos (B.nonneg _) one_pos
    have hsq (n : ℕ) :
        (G (D t) (R (s n))) ^ 2 ≤ ((1/2:ℝ)^n)^4 * k := by
      let c := G (D t) (R (s n)) / k
      have hc : c * k = G (D t) (R (s n)) := div_mul_cancel₀ _ hk.ne'
      have hr : R (s n + (c:ℂ) • t) = R (s n) - (c:ℂ) • D t := by
        simp only [R,map_add,map_smul,sub_add_eq_sub_sub]
      have hh := hl (s n + (c:ℂ) • t)
      rw [hr,B.affine,← hc] at hh
      have he : c^2 * k ≤ ((1/2:ℝ)^n)^4 := by
        have hdef : k = G (D t) (D t) + 1 := rfl
        rw [hdef] at hh ⊢
        linarith only [hh,h n,sq_nonneg c]
      rw [← hc,mul_pow]
      simpa only [sq k,mul_assoc] using mul_le_mul_of_nonneg_right he hk.le
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).pow 4
    have hz : Tendsto (fun n => G (D t) (R (s n)) ^ 2) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => sq_nonneg _) hsq
      simpa using ht.mul_const k
    have hv := hz.sqrt
    simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using hv

end PositivePair
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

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

private theorem re_metric_symm (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (u v : L) :
    (P.reduction.pair u (P.dag i z v)).re = (P.reduction.pair v (P.dag i z u)).re := by
  rw [P.reduction.symmetric,P.reduction.symmetric v]
  change (fiberMetric P i z v u).re = (fiberMetric P i z u v).re
  rw [fiberMetric_symm P i z hz]
  rfl

theorem gaugeDensity_add (u v w : Bar J × Hol J) :
    gaugeDensity P (u + v) w = gaugeDensity P u w + gaugeDensity P v w := by
  funext i z
  change (P.reduction.pair (u.1.val i z + v.1.val i z) (P.dag i z (w.1.val i z)) +
    P.reduction.pair (u.2.val i z + v.2.val i z) (P.dag i z (w.2.val i z))).re = _
  simp only [gaugeDensity,Pi.add_apply,map_add,LinearMap.add_apply,Complex.add_re]
  ring

theorem gaugeDensity_smul (a : ℝ) (u v : Bar J × Hol J) :
    gaugeDensity P ((a:ℂ) • u) v = a • gaugeDensity P u v := by
  funext i z
  change (P.reduction.pair ((a:ℂ) • u.1.val i z) (P.dag i z (v.1.val i z)) +
    P.reduction.pair ((a:ℂ) • u.2.val i z) (P.dag i z (v.2.val i z))).re = _
  simp only [gaugeDensity,Pi.smul_apply,map_smul,LinearMap.smul_apply,Complex.add_re,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

variable [CompactSpace X] [T2Space X]

theorem gaugePair_positive : PositivePair (gaugePair P) where
  add u v w := by
    rw [gaugePair,gaugeDensity_add]
    exact chartIntegral_add (gauge_isDensity P u w) (gauge_isDensity P v w)
  smul a u v := by
    rw [gaugePair,gaugeDensity_smul]
    exact chartIntegral_smul (gauge_isDensity P u v) a
  symm u v := by
    apply chartIntegral_congr
    intro i z hz
    unfold gaugeDensity
    rw [Complex.add_re,Complex.add_re,re_metric_symm P i z hz (u.1.val i z),
      re_metric_symm P i z hz (u.2.val i z)]
  nonneg := gaugePair_nonneg P

/-- The residuals of smooth infinitesimal gauge transformations converge
in energy and annihilate every smooth gauge direction in the limit. -/
theorem gauge_minimizing (b : Bar J) (p : Hol J) :
    ∃ s : ℕ → Sec J,
      (∀ n m, gaugePair P (gaugeD P (s n - s m)) (gaugeD P (s n - s m)) ≤
        2 * (((1/2:ℝ)^n)^4 + ((1/2:ℝ)^m)^4)) ∧
      ∀ t, Tendsto (fun n => gaugePair P (gaugeD P t) ((b,p) - gaugeD P (s n)))
        atTop (𝓝 0) :=
  (gaugePair_positive P).approximate (gaugeD P) (b,p)

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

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


variable [CompactSpace X] [T2Space X]

private theorem rapid_root (C : ℝ) (hC : 0 < C) (n : ℕ) (x : ℝ)
    (hx : x ^ 2 ≤ C * (2 * (((1/2:ℝ)^(n+1))^4 + ((1/2:ℝ)^n)^4))) :
    x ≤ Real.sqrt (4 * C) * ((1/2:ℝ)^n)^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [pow_succ _ n] at hx
  linarith only [hx,show 0 ≤ C * ((1/2:ℝ)^n)^4 by positivity]

theorem rapid_gauge_sequence (b : Bar J) (p : Hol J) :
    ∃ s : ℕ → Sec J, (∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ r, ∃ C : ℝ, 0 < C ∧
      ∀ n, lpNorm (fun z => (Module.finBasis ℂ L).coord r
        ((gaugeD P (s (n+1)-s n)).1.val i z)) 2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2 ∧
      lpNorm (fun z => (Module.finBasis ℂ L).coord r
        ((gaugeD P (s (n+1)-s n)).2.val i z)) 2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2) ∧
      ∀ t, Tendsto (fun n => gaugePair P (gaugeD P t) ((b,p) - gaugeD P (s n)))
        atTop (𝓝 0) := by
  obtain ⟨s,hs,ht⟩ := gauge_minimizing P b p
  refine ⟨s,?_,ht⟩
  intro i K hK hk r
  obtain ⟨C,hC,h⟩ := gaugeCoordinateNorm P i K hK hk
  refine ⟨Real.sqrt (4*C),by positivity,?_⟩
  intro n
  obtain ⟨ha,hb⟩ := h (gaugeD P (s (n+1)-s n)) r
  have he := mul_le_mul_of_nonneg_left (hs (n+1) n) hC.le
  exact ⟨rapid_root C hC n _ (ha.trans he),rapid_root C hC n _ (hb.trans he)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

