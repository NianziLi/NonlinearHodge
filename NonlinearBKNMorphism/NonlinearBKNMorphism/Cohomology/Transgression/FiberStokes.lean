import NonlinearBKNMorphism.Cohomology.Transgression.LocalizedDerivative

/-!
# Stokes in the top vertical degree

For a primitive one degree below the fiber dimension, every omitted
slot in the differential is vertical. Its derivative integrates to zero
on each fiber chart. Transfer to a common chart before adding the
derivatives of the partition weights.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold Classical

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {m : ℕ} {P : SubmersionAtlas μ τ ν f q}
    {e : Module.Basis (Fin (2*(m+1))) ℝ V}
    {O : Subfibrations.TwoForm (B × V) X}
    {σ : X → (B × V) [⋀^Fin (2*m+1)]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ B] [MeasurableSpace B] in
private theorem integral_vertical_top [BorelSpace V] [ν.IsAddHaarMeasure]
    {d : ℕ} {H : B × V → (B × V) [⋀^Fin d]→L[ℝ] ℝ}
    (y : B) (v : Fin (d+1) → V) (hc : HasCompactSupport H)
    (hr : ∀ z, ContDiffAt ℝ ∞ H (y,z)) :
    (∫ z, extDeriv H (y,z) (fun i => (0, v i)) ∂ν) = 0 := by
  let a (i : Fin (d+1)) : B × V := (0, v i)
  let F (i : Fin (d+1)) (t : B × V) := H t (i.removeNth a)
  let g (i : Fin (d+1)) (z : V) := F i (y,z)
  have hg (i) : HasCompactSupport (g i) := by
    apply slice_compact_of_compact (h := F i)
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro t ht
    refine subset_tsupport _ fun hn => ht ?_
    change H t (i.removeNth a) = 0
    rw [hn]
    rfl
  have hs (i z) : ContDiffAt ℝ ∞ (F i) (y,z) :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth a)).contDiff.contDiffAt.comp (y,z) (hr z)
  have hd (i) : ContDiff ℝ 1 (g i) := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    exact ((hs i z).of_le (by simp)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have he (z : V) : extDeriv H (y,z) a =
      ∑ i : Fin (d+1), (-1 : ℝ) ^ (i : ℕ) * fderiv ℝ (g i) z (v i) := by
    rw [extDeriv_apply ((hr z).differentiableAt (by simp))]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
    have hh := ((hs i z).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_const y z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    exact (DFunLike.congr_fun hh.fderiv (v i)).symm
  change (∫ z, extDeriv H (y,z) a ∂ν) = 0
  simp_rw [he]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, chart_stokes ν (g i) (v i) (hd i) (hg i), mul_zero]
  · intro i _
    have h := ((hd i).continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v i))
    exact (h.integrable_of_hasCompactSupport ((hg i).fderiv_apply ℝ (v i))).const_mul _

private def signedVertical (P : SubmersionAtlas μ τ ν f q)
    (e : Module.Basis (Fin (2*(m+1))) ℝ V) (O : Subfibrations.TwoForm (B × V) X)
    (σ : X → (B × V) [⋀^Fin (2*m+1)]→L[ℝ] ℝ) (i : Fin P.count) (t : B × V) :=
  P.orientation e O i t • P.localizedForm σ i t

private def topCoeff (P : SubmersionAtlas μ τ ν f q)
    (e : Module.Basis (Fin (2*(m+1))) ℝ V) (O : Subfibrations.TwoForm (B × V) X)
    (σ : X → (B × V) [⋀^Fin (2*m+1)]→L[ℝ] ℝ) (i : Fin P.count) (t : B × V) :=
  extDeriv (P.signedVertical e O σ i) t (fun j => (0, e j))

private theorem signedVertical_supported (i : Fin P.count) :
    HasCompactSupport (P.signedVertical e O σ i) ∧
      tsupport (P.signedVertical e O σ i) ⊆ (P.patch i).chart.target := by
  have he := tsupport_smul_subset_right (P.orientation e O i) (P.localizedForm σ i)
  exact ⟨(P.localizedForm_supported σ i).1.of_isClosed_subset (isClosed_tsupport _) he,
    he.trans (P.localizedForm_supported σ i).2⟩

private theorem topCoeff_supported : P.Supported (P.topCoeff e O σ) := by
  intro i
  have hc := signedVertical_supported (e := e) (O := O) (σ := σ) i
  have he : tsupport (P.topCoeff e O σ i) ⊆ tsupport (P.signedVertical e O σ i) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro t ht
    by_contra hn
    have h : P.signedVertical e O σ i =ᶠ[𝓝 t] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    have hz : extDeriv (P.signedVertical e O σ i) t = 0 := by
      rw [h.extDeriv_eq, extDeriv, fderiv_fun_const]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (B × V) ℝ (n := 2*m+1))
    apply ht
    change extDeriv (P.signedVertical e O σ i) t _ = 0
    rw [hz]
    rfl
  exact ⟨hc.1.of_isClosed_subset (isClosed_tsupport _) he, he.trans hc.2⟩

private theorem Orients.signedVertical_smooth (ho : P.Orients e O) (hg : P.RegularForm σ)
    (i : Fin P.count) (t : B × V) (hy : t.1 ∈ q.target) :
    ContDiffAt ℝ ∞ (P.signedVertical e O σ i) t := by
  by_cases ht : t ∈ (P.patch i).chart.target
  · exact (ho.regular i t ht hy).smul (hg.localizedForm_smooth i).contDiffAt
  · have h := signedVertical_supported (e := e) (O := O) (σ := σ) i
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun hn => ht (h.2 hn))

private theorem Orients.topCoeff_smooth (ho : P.Orients e O) (hg : P.RegularForm σ) :
    P.SmoothAbove (P.topCoeff e O σ) := by
  intro i t hy
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (B × V) ℝ (n := 2*m+1)
  have hd := L.contDiff.contDiffAt.comp t
    ((ho.signedVertical_smooth hg i t hy).fderiv_right (m := ∞) (by simp))
  exact (ContinuousAlternatingMap.apply ℝ (B × V) ℝ
    (fun j => (0, e j))).contDiff.contDiffAt.comp t hd

private theorem Orients.topCoeff_eq (ho : P.Orients e O)
    (σ : X → (B × V) [⋀^Fin (2*m+1)]→L[ℝ] ℝ) (i : Fin P.count) (t : B × V)
    (ht : t ∈ (P.patch i).chart.target) (hy : t.1 ∈ q.target) :
    P.topCoeff e O σ i t = P.orientation e O i t *
      extDeriv (P.localizedForm σ i) t (fun j => (0, e j)) := by
  have h : P.signedVertical e O σ i =ᶠ[𝓝 t] P.orientation e O i t • P.localizedForm σ i := by
    filter_upwards [ho.locally_constant i ht hy] with z hz
    rw [signedVertical, Pi.smul_apply, hz]
  rw [topCoeff, h.extDeriv_eq, extDeriv_smul]
  rfl

variable [ChartedSpace B S]

private theorem Orients.sum_topCoeff (ho : P.Orients e O)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f) (hg : P.RegularForm σ)
    (i : Fin P.count) (s : S) (hs : s ∈ q.source)
    (z : V) (hz : (q s,z) ∈ (P.patch i).chart.target) :
    (∑ j, P.transferCoeff P i j (P.topCoeff e O σ j) s z) =
      P.orientation e O i (q s,z) * extDeriv (P.inProduct σ i) (q s,z)
        (fun j => (0, e j)) := by
  have he : q ∘ q.symm =ᶠ[𝓝 (q s)] id := by
    filter_upwards [q.open_target.mem_nhds (q.map_source hs)] with y hy
    exact q.right_inv hy
  have ha : DifferentiableAt ℝ (q ∘ q.symm) (q s) :=
    differentiableAt_id.congr_of_eventuallyEq he
  let M := ContinuousAlternatingMap.apply ℝ (B × V) ℝ (fun j => (0, e j))
  change _ = P.orientation e O i (q s,z) * M (extDeriv (P.inProduct σ i) (q s,z))
  rw [← partition_extDeriv hf hg i s hs z hz, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : z ∈ P.overlap P i j (q s)
  · rw [ite_eq_left h, transferCoeff, indicator_of_mem h,
      ho.topCoeff_eq σ j _ (verticalChange_mem hs h).1 (q.map_source hs)]
    have hd : P.changeMap P i j (q s,z) = _ := chart_verticalChange hs h
    rw [hd]
    unfold orientation verticalCoeff
    rw [← powerField_inProduct, ← powerField_inProduct, inProduct_change hs (powerField O (m+1)) h]
    let u : Fin 0 → B := fun i => i.elim0
    exact (oriented_relativeEval_comp e _ _ (changeMap_vertical hs h ha) u u
      (fun i => i.elim0) _ _).symm
  · rw [ite_eq_right h, transferCoeff, indicator_of_notMem h, map_zero, mul_zero]

/-- Fiber Stokes at vertical degree 2(m+1), after summing on the overlaps. -/
theorem Orients.fiber_stokes [BorelSpace V] [ν.IsAddHaarMeasure] (ho : P.Orients e O)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f) (hg : P.RegularForm σ)
    {y : B} (hy : y ∈ q.target) :
    P.fiberIntegral (fun i t => P.orientation e O i t *
      extDeriv (P.inProduct σ i) t (fun j => (0, e j))) y = 0 := by
  have hz : P.integrate (P.topCoeff e O σ) y = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    exact integral_vertical_top (ν := ν) (d := 2*m+1) y e
      (signedVertical_supported (e := e) (O := O) (σ := σ) i).1
      (fun z => ho.signedVertical_smooth hg i (y,z) hy)
  obtain ⟨s,hs,rfl⟩ := q.surjOn hy
  rw [integrate_change hs hs P topCoeff_supported (ho.topCoeff_smooth hg)] at hz
  refine Eq.trans ?_ hz
  unfold fiberIntegral integrate slice
  refine Finset.sum_congr rfl fun i _ => ?_
  apply integral_congr_ae
  filter_upwards with z
  unfold localize
  by_cases ht : (q s,z) ∈ (P.patch i).chart.target
  · rw [ho.sum_topCoeff hf hg i s hs z ht]
  · have h : P.cutoff i (q s,z) = 0 := by
      by_contra hn
      exact ht ((P.cutoff_supported i).2 (subset_tsupport _ hn))
    rw [h, zero_mul, zero_mul]

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

