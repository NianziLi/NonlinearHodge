import NonlinearBKNMorphism.Geometry.HodgeVariation.CurvatureDensity
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

open SurfaceMarking

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (h : ComplexAtlas X)

local notation "c" => chartAt ℂ


open private cutPlane_integrable from NonlinearBKNMorphism.Geometry.HodgeVariation.HiggsHamiltonianDescent

variable [CompactSpace X]
    {A : Type*} (U : AtlasPartition (charts h) A)

private theorem integral_nonneg_zero {f : ℂ → ℂ} (hi : Integrable f)
    (hc : Continuous f) (hf : ∀ z, 0 ≤ (f z).re) :
    0 ≤ (∫ z, f z).re ∧ ((∫ z, f z).re = 0 → ∀ z, (f z).re = 0) := by
  have he : (∫ z, (f z).re) = (∫ z, f z).re := integral_re hi
  rw [← he]
  refine ⟨integral_nonneg hf,fun hz => ?_⟩
  have ha : (fun z => (f z).re) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hf hi.re).mp hz
  exact congrFun (Measure.eq_of_ae_eq ha (Complex.continuous_re.comp hc) continuous_zero)

theorem atlasIntegral_nonneg_zero {D : X → ℂ → ℂ} (hd : Density h D)
    (hn : ∀ x, 0 ≤ (D x (c x x)).re) :
    0 ≤ (atlasIntegral U D).re ∧
      ((atlasIntegral U D).re = 0 → ∀ x, (D x (c x x)).re = 0) := by
  obtain ⟨s,hone,hs⟩ := atlasIntegral_finite U
  let F (a : A) := cutPlane (U.p a) (D (U.p a).i)
  have hF (a : A) : 0 ≤ (∫ z, F a z).re ∧
      ((∫ z, F a z).re = 0 → ∀ z, (F a z).re = 0) := by
    let p := U.p a
    have hr := (cutPlane_regular p (D p.i) (hd.2 p.i)).2.2
    apply integral_nonneg_zero (cutPlane_integrable p _ (hd.2 p.i))
      (continuous_iff_continuousAt.mpr fun z => (hr z).continuousAt)
    intro z
    by_cases hz : z ∈ (c p.i).target
    · let x := (c p.i).symm z
      have hx := hd.1 p.i x x ((c p.i).map_target hz) (mem_chart_source _ _)
      change D p.i (c p.i x) = _ * D x (c x x) at hx
      rw [show c p.i x = z from (c p.i).right_inv hz,mul_conj] at hx
      rw [cutPlane,Set.indicator_of_mem (show z ∈ ((charts h).e p.i).target from hz),Cut.c,hx]
      simp only [Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact mul_nonneg (p.nonneg _) (mul_nonneg (normSq_nonneg _) (hn x))
    · rw [cutPlane,Set.indicator_of_notMem (show z ∉ ((charts h).e p.i).target from hz)]
      exact le_rfl
  rw [hs D,re_sum]
  have hnn : ∀ a ∈ s, 0 ≤ (∫ z, F a z).re := fun a _ => (hF a).1
  refine ⟨Finset.sum_nonneg hnn,fun hzero x => ?_⟩
  obtain ⟨a,ha,hax⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hone x).trans_ne one_ne_zero)
  let p := U.p a
  have hw : p.w x ≠ 0 := by
    intro hw
    apply hax
    change (p.w x : ℂ) = 0
    rw [hw,ofReal_zero]
  have hi : x ∈ (c p.i).source := p.inside (by
    by_contra h'
    exact hw (p.vanish x h'))
  have hh := (hF a).2 ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero a ha) (c p.i x)
  change (cutPlane p (D p.i) (((charts h).e p.i) x)).re = 0 at hh
  rw [cutPlane,Set.indicator_of_mem (((charts h).e p.i).map_source hi),Cut.c,
    ((charts h).e p.i).left_inv hi] at hh
  simp only [Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hh
  have hdz : (D p.i (c p.i x)).re = 0 := (mul_eq_zero.mp hh).resolve_left hw
  have hx := hd.1 x p.i x (mem_chart_source _ _) hi
  change D x (c x x) = _ * D p.i (c p.i x) at hx
  rw [hx,mul_conj,Complex.mul_re,hdz,ofReal_im,mul_zero,zero_mul,sub_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
end
