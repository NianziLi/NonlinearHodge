import ComplexFiberBundle.Geometry.Energy.VerticalHermitianMetric

noncomputable section

open Complex LieAlgebra MeasureTheory Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

namespace ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open HitchinFirstVariation HiggsJets HiggsJets.QuadraticInvariant

private theorem scalarProductSmooth {f k : ℂ → L} {z : ℂ}
    (hf : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (f w)) z)
    (hk : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (k w)) z) :
    ContDiffAt ℝ ∞ (fun w => killingForm ℂ L (f w) (k w)) z := by
  let e := Module.finBasis ℂ L
  rw [show (fun w => killingForm ℂ L (f w) (k w)) =
    fun w => ∑ i, e.coord i (f w) * killingForm ℂ L (e i) (k w)
    from funext fun w => killingExpansion e (f w) (k w)]
  apply ContDiffAt.sum
  intro i _
  exact (hf _).mul (hk _)

theorem coefficient_smooth (u v : V P) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (coefficient P u v i) z := by
  have h₁ (l : L →ₗ[ℂ] ℂ) :
      ContDiffAt ℝ ∞ (fun w => l (P.dag i w (v.val.1 i w))) z := by
    have e : (fun w => l (P.dag i w (v.val.1 i w))) =
        fun w => -l ((C P v).val.2 i w) := by
      funext w
      rw [(C_apply P v i w).2,map_neg,neg_neg]
    rw [e]
    exact ((toCycle P (C P v)).property.2.1.2.1 i z hz l).neg
  have h₂ (l : L →ₗ[ℂ] ℂ) :
      ContDiffAt ℝ ∞ (fun w => l (P.dag i w (v.val.2 i w))) z := by
    have e : (fun w => l (P.dag i w (v.val.2 i w))) =
        fun w => l ((C P v).val.1 i w) := by
      funext w
      rw [(C_apply P v i w).1]
    rw [e]
    exact (toCycle P (C P v)).property.1.2.1 i z hz l
  exact (scalarProductSmooth ((toCycle P u).property.1.2.1 i z hz) h₁).add
    (scalarProductSmooth ((toCycle P u).property.2.1.2.1 i z hz) h₂)

private theorem coeff_square {D : PrincipalJet J} (h : HitchinConnection P D)
    (u : V P) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    0 ≤ (coefficient P u u i z).re ∧
      ((coefficient P u u i z).re = 0 → u.val.1 i z = 0 ∧ u.val.2 i z = 0) := by
  have hh (a : L) : 0 ≤ (killingForm ℂ L a (P.dag i z a)).re ∧
      ((killingForm ℂ L a (P.dag i z a)).re = 0 → a = 0) := by
    by_cases ha : a = 0
    · simp [ha]
    have hv := fiberMetric_pos P i z hz a ha
    rw [fiberMetric,metric_killing h] at hv
    rw [killingSwap]
    exact ⟨hv.le,fun he => (hv.ne' he).elim⟩
  unfold coefficient
  rw [Complex.add_re]
  have h₁ := hh (u.val.1 i z)
  have h₂ := hh (u.val.2 i z)
  refine ⟨add_nonneg h₁.1 h₂.1,fun he => ?_⟩
  obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg h₁.1 h₂.1).mp he
  exact ⟨h₁.2 ha,h₂.2 hb⟩

variable [CompactSpace X]

/-- A nonnegative smooth density with zero integral vanishes over
every point in a chart where a partition function is positive. -/
private theorem positive_integral {α : Type*} (U : AtlasPartition j α) (f : ι → ℂ → ℂ)
    (hs : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (f i) z)
    (hn : ∀ i z, z ∈ (j.e i).target → 0 ≤ (f i z).re) :
    0 ≤ (atlasIntegral U f).re ∧
      ((atlasIntegral U f).re = 0 → ∀ x, ∃ i, x ∈ (j.e i).source ∧ (f i (j.e i x)).re = 0) := by
  classical
  let q (a : α) := cutPlane (U.p a) (f (U.p a).i)
  let r (a : α) := fun z => (q a z).re
  have regular (a : α) : Continuous (q a) ∧ Integrable (q a) := by
    obtain ⟨hk,ho,ht⟩ := cutPlane_regular (U.p a) _ (hs (U.p a).i)
    have hc : Continuous (q a) := continuous_iff_continuousAt.mpr fun z => (ht z).continuousAt
    have hcpt : HasCompactSupport (q a) := by
      change IsCompact (closure (Function.support (q a)))
      apply hk.of_isClosed_subset isClosed_closure
      apply closure_minimal _ hk.isClosed
      intro z hz
      by_contra h
      exact hz (ho z h)
    exact ⟨hc,hc.integrable_of_hasCompactSupport hcpt⟩
  have onChart (a : α) (z : ℂ) (hz : z ∈ (j.e (U.p a).i).target) :
      r a z = (U.p a).w ((j.e (U.p a).i).symm z) * (f (U.p a).i z).re := by
    simp [r,q,cutPlane,Set.indicator_of_mem hz,Cut.c]
  have nn (a : α) (z : ℂ) : 0 ≤ r a z := by
    by_cases hz : z ∈ (j.e (U.p a).i).target
    · rw [onChart a z hz]
      exact mul_nonneg ((U.p a).nonneg _) (hn _ _ hz)
    · simp [r,q,cutPlane,Set.indicator_of_notMem hz]
  obtain ⟨s,hone,he⟩ := atlasIntegral_finite U
  have eq : (atlasIntegral U f).re = ∑ a ∈ s, ∫ z, r a z := by
    rw [he,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact (integral_re (regular a).2).symm
  have hi : ∀ a ∈ s, 0 ≤ (∫ z, r a z) := fun a _ => integral_nonneg (nn a)
  rw [eq]
  refine ⟨Finset.sum_nonneg hi,?_⟩
  intro hzero x
  obtain ⟨a,ha,hw⟩ : ∃ a ∈ s, (U.p a).w x ≠ 0 := by
    by_contra! heq
    have hz : (∑ a ∈ s, (U.p a).c x) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [Cut.c,heq a ha,Complex.ofReal_zero]
    exact one_ne_zero ((hone x).symm.trans hz)
  have hi₀ : (∫ z, r a z) = 0 :=
    le_antisymm ((Finset.single_le_sum hi ha).trans hzero.le) (hi a ha)
  have hae : r a =ᵐ[volume] (0 : ℂ → ℝ) :=
    (integral_eq_zero_iff_of_nonneg (nn a) (regular a).2.re).mp hi₀
  have vanish (z : ℂ) : r a z = 0 := by
    by_contra h
    have hc : Continuous (r a) := Complex.continuous_re.comp (regular a).1
    have h0 : Continuous (fun _ : ℂ => (0 : ℝ)) := continuous_const
    have ho : IsOpen {w | r a w ≠ 0} := (isClosed_eq hc h0).isOpen_compl
    exact (ho.measure_pos volume ⟨z,h⟩).ne' (ae_iff.mp hae)
  have hx : x ∈ (j.e (U.p a).i).source :=
    (U.p a).inside (by by_contra ho; exact hw ((U.p a).vanish _ ho))
  refine ⟨_,hx,?_⟩
  have h : r a (j.e (U.p a).i x) = 0 := vanish _
  rw [onChart _ _ ((j.e _).map_source hx),(j.e _).left_inv hx] at h
  exact (mul_eq_zero.mp h).resolve_left hw

variable [T2Space X]

theorem g_pos {D : PrincipalJet J} (h : HitchinConnection P D) {u : V P} (hu : u ≠ 0) :
    0 < g P u u := by
  obtain ⟨hn,he⟩ := positive_integral (partition j).atlas (coefficient P u u)
    (coefficient_smooth P u u) (fun i z hz => (coeff_square P h u i z hz).1)
  rw [g_formula P (partition j).atlas]
  apply mul_pos (by norm_num)
  refine lt_of_le_of_ne hn ?_
  intro hz
  apply hu
  apply harmonic_ext
  intro i z hi
  let x := (j.e i).symm z
  obtain ⟨k,hk,heq⟩ := he hz.symm x
  obtain ⟨e₁,e₂⟩ := (coeff_square P h u k _ ((j.e k).map_source hk)).2 heq
  have hx : x ∈ (j.e i).source := (j.e i).map_target hi
  have g₁ := u.property.1.2.2 i k x hx hk
  have g₂ := u.property.2.1.2.2 i k x hx hk
  have e : j.e i x = z := (j.e i).right_inv hi
  rw [e,e₁,map_zero,smul_zero] at g₁
  rw [e,e₂,map_zero,smul_zero] at g₂
  exact ⟨g₁,g₂⟩

end ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
end
