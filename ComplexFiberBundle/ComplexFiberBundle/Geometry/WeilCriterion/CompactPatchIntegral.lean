import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.NormNum

/-! Continuous holomorphic-frame kernels with a finite-dimensional
input have compact integral operators. A finite sum of these will be
the error term in the dbar problem of Corollary 3.24. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology

namespace ComplexFiberBundle.Cohomology.SerreDuality

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem compact_patch_integral
    {K : Set ℂ} (hk : IsCompact K) (A : ℂ → E →L[ℂ] X) (ha : ContinuousOn A K)
    (v : X → ℂ → E) (hv : ∀ x, ContinuousOn (v x) K)
    (hn : ∀ x z, z ∈ K → ‖v x z‖ ≤ ‖x‖) :
    IsCompactOperator (fun x => ∫ z in K, A z (v x z)) := by
  let _ := NormedSpace.restrictScalars ℝ ℂ X
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  let C : Set X := (fun p : ℂ × E => A p.1 p.2) '' (K ×ˢ closedBall 0 1)
  have hc : IsCompact C :=
    (hk.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((ha.comp continuous_fst.continuousOn (fun _ hp => (hp : _ ∈ K ×ˢ closedBall (0:E) 1).1)).clm_apply
        continuous_snd.continuousOn)
  have hc' : IsCompact (closure (convexHull ℝ C)) :=
    hc.totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure
  by_cases hz : volume K = 0
  · simp only [Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
    exact isCompactOperator_zero
  let g : X → X := fun y => volume.real K • y
  refine ⟨g '' closure (convexHull ℝ C),hc'.image (continuous_const.smul continuous_id),?_⟩
  filter_upwards [closedBall_mem_nhds (0 : X) (show (0:ℝ)<1 by norm_num)] with x hx
  let f := fun z => A z (v x z)
  have hfi : IntegrableOn f K := (ha.clm_apply (hv x)).integrableOn_compact hk
  have hmem : ∀ᵐ z ∂volume.restrict K, f z ∈ convexHull ℝ C := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with z h
    exact subset_convexHull ℝ C ⟨(z,v x z),⟨h,mem_closedBall_zero_iff.mpr
      ((hn x z h).trans (mem_closedBall_zero_iff.mp hx))⟩,rfl⟩
  exact ⟨_,(convex_convexHull ℝ C).set_average_mem_closure hz hk.measure_lt_top.ne hmem hfi,
    measure_smul_setAverage f hk.measure_lt_top.ne⟩

theorem compact_patch_sum {ι : Type*} [Fintype ι]
    (K : ι → Set ℂ) (hk : ∀ i, IsCompact (K i))
    (A : ι → ℂ → E →L[ℂ] X) (ha : ∀ i, ContinuousOn (A i) (K i))
    (v : X → ι → ℂ → E) (hv : ∀ x i, ContinuousOn (v x i) (K i))
    (hn : ∀ x i z, z ∈ K i → ‖v x i z‖ ≤ ‖x‖) :
    IsCompactOperator (fun x => ∑ i, ∫ z in K i, A i z (v x i z)) := by
  classical
  suffices ∀ s : Finset ι,
      IsCompactOperator (fun x => ∑ i ∈ s, ∫ z in K i, A i z (v x i z)) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (compact_patch_integral (hk i) (A i) (ha i) (fun x => v x i)
      (fun x => hv x i) (fun x => hn x i)).add ih

end ComplexFiberBundle.Cohomology.SerreDuality
end
