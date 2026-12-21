import NonlinearBKNMorphism.Cohomology.Transgression.FiberOverlap

/-!
# Transfer of a sum of compactly supported coefficients

Transfer each summand with the absolute determinant of the vertical
coordinate change. This applies to derivatives of localized forms as
well as to forms multiplied by the partition weights.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ μ' : Measure X} {τ τ' : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    {r : OpenPartialHomeomorph S B} (Q : SubmersionAtlas μ' τ' ν f r)

def transferCoeff (i : Fin P.count) (j : Fin Q.count) (h : B × V → ℝ) (s : S) (z : V) :=
  (P.overlap Q i j (q s)).indicator (fun w =>
    |(fderiv ℝ (P.verticalChange Q i j (q s)) w).det| *
    h (r s,P.verticalChange Q i j (q s) w)) z

def weightedCoeff (i : Fin P.count) (j : Fin Q.count) (h : B × V → ℝ) (t : B × V) :=
  P.weight i ((Q.patch j).chart.symm t) * h t

variable [FiniteDimensional ℝ V] [BorelSpace V] [ν.IsAddHaarMeasure]
    {P Q} {g : Fin Q.count → B × V → ℝ}
    {s : S} (hs : s ∈ q.source) (hr : s ∈ r.source)

include hr in
omit [FiniteDimensional ℝ V] in
theorem weighted_integrable (hc : Q.Supported g) (hg : Q.SmoothAbove g)
    (i : Fin P.count) (j : Fin Q.count) :
    Integrable (fun z => P.weightedCoeff Q i j (g j) (r s,z)) ν := by
  have hk : HasCompactSupport (fun z => P.weight i ((Q.patch j).chart.symm (r s,z)) *
      g j (r s,z)) := (slice_compact_of_compact (hc j).1 (r s)).mul_left
  apply Continuous.integrable_of_hasCompactSupport _ hk
  apply continuous_of_tsupport
  intro z hz
  let c := (Q.patch j).chart
  have hm : (r s,z) ∈ c.target := by
    refine (hc j).2 ?_
    have h : Continuous (fun z : V => (r s,z)) := continuous_const.prodMk continuous_id
    have hk' : tsupport (fun z => g j (r s,z)) ⊆
        (fun z => (r s,z)) ⁻¹' tsupport (g j) :=
      closure_minimal (fun _ h' => subset_tsupport _ h')
        ((isClosed_tsupport _).preimage h)
    exact hk' (tsupport_mul_subset_right hz)
  have h : ContinuousAt (fun z : V => (r s,z)) z :=
    continuousAt_const.prodMk_nhds continuousAt_id
  exact ((P.smooth i).continuous.continuousAt.comp
    ((c.continuousAt_symm hm).comp h)).mul ((hg j _ (r.map_source hr)).continuousAt.comp h)

include hs hr

theorem transfer_weighted (hc : Q.Supported g) (hg : Q.SmoothAbove g)
    (i : Fin P.count) (j : Fin Q.count) :
    Integrable (fun z => P.cutoff i (q s,z) * P.transferCoeff Q i j (g j) s z) ν ∧
    (∫ z, P.cutoff i (q s,z) * P.transferCoeff Q i j (g j) s z ∂ν) =
      ∫ w, P.weightedCoeff Q i j (g j) (r s,w) ∂ν := by
  let U := P.overlap Q i j (q s)
  let F := P.verticalChange Q i j (q s)
  let h := fun w => P.weightedCoeff Q i j (g j) (r s,w)
  have hm := (P.overlap_open Q i j (q s)).measurableSet
  have hd : ∀ z ∈ U, HasFDerivWithinAt F (fderiv ℝ F z) U z := fun z hz =>
    (((P.verticalChange_smooth Q i j (q s)).contDiffAt
      ((P.overlap_open Q i j _).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hj := P.verticalChange_inj Q i j hs
  have he : (fun z => P.cutoff i (q s,z) * P.transferCoeff Q i j (g j) s z) =
      U.indicator (fun z => |(fderiv ℝ F z).det| • h (F z)) := by
    funext z
    by_cases hz : z ∈ P.overlap Q i j (q s)
    · have ew : P.cutoff i (q s,z) = P.weight i ((P.patch i).chart.symm (q s,z)) :=
        ((congrArg (P.cutoff i) ((P.patch i).chart.right_inv hz.1)).symm.trans
          (P.cutoff_eq i _ ((P.patch i).chart.map_target hz.1)))
      unfold transferCoeff h weightedCoeff F U
      rw [indicator_of_mem hz,indicator_of_mem hz,ew,verticalChange_symm hs hz,smul_eq_mul,
        mul_left_comm]
    · simp only [transferCoeff,U,indicator_of_notMem hz,mul_zero]
  have hv : ∀ w ∉ F '' U, h w = 0 := by
    intro w hw
    rw [show F '' U = _ from P.verticalChange_image Q i j hs hr] at hw
    by_contra hn
    exact hw ⟨(hc j).2 (subset_tsupport _ (right_ne_zero_of_mul hn)),
      P.support i (subset_tsupport _ (left_ne_zero_of_mul hn))⟩
  rw [he]
  refine ⟨(integrable_indicator_iff hm).mpr
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul ν hm hd hj h).mp
      (weighted_integrable hr hc hg i j).integrableOn),?_⟩
  rw [integral_indicator hm,
    ← integral_image_eq_integral_abs_det_fderiv_smul ν hm hd hj h]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hv

/-- Integrate a sum expressed in another family of relative charts. -/
theorem integrate_change (P : SubmersionAtlas μ τ ν f q)
    (hc : Q.Supported g) (hg : Q.SmoothAbove g) :
    Q.integrate g (r s) =
      ∑ i, ∫ z, P.cutoff i (q s,z) * ∑ j, P.transferCoeff Q i j (g j) s z ∂ν := by
  have h (i : Fin P.count) :
      (∫ z, P.cutoff i (q s,z) * ∑ j, P.transferCoeff Q i j (g j) s z ∂ν) =
      ∑ j, ∫ w, P.weightedCoeff Q i j (g j) (r s,w) ∂ν := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => (transfer_weighted hs hr hc hg i j).1]
    exact Finset.sum_congr rfl fun j _ => (transfer_weighted hs hr hc hg i j).2
  simp_rw [h]
  rw [Finset.sum_comm]
  unfold integrate slice
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_finsetSum _ fun i _ => weighted_integrable hr hc hg i j]
  apply integral_congr_ae
  filter_upwards with w
  simp only [weightedCoeff,← Finset.sum_mul]
  by_cases hw : g j (r s,w) = 0
  · rw [hw,mul_zero]
  have ht := (hc j).2 (subset_tsupport _ hw)
  have he := Q.inverse_projects j ht (r.map_source hr)
  rw [show (r s,w).1 = r s from rfl,r.left_inv hr] at he
  rw [P.partition _ (by rwa [he]),one_mul]

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

