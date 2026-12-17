import ComplexFiberBundle.Geometry.WeilCriterion.CurveScalarPartition
import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveFrames
import ComplexFiberBundle.Cohomology.Dolbeault.LocalDolbeault
import ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

noncomputable section
open TopologicalSpace Filter Set Complex MeasureTheory
open scoped ContDiff Topology ComplexConjugate
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil.Remak
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

namespace ComplexFiberBundle.Cohomology.SerreDuality
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- The two normalizations of the scalar Dolbeault coefficient coincide. -/
theorem scalar_dbar_one (f : ℂ → ℂ) (z : ℂ) :
    LocalDolbeault.dbar f z 1 = dbar f z := by
  simp only [LocalDolbeault.dbar, LocalDolbeault.antiPart_apply, dbar, smul_eq_mul, mul_one]

private lemma planar_stokes (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f)
    {K : Set ℂ} (hK : IsCompact K) (hoff : ∀ z, z ∉ K → f z = 0) :
    (∫ z : ℂ, dbar f z) = 0 := by
  have hfi : Integrable f (volume : Measure ℂ) :=
    hf.continuous.integrable_of_hasCompactSupport (support_compact hK hoff)
  have dir (v : ℂ) : Integrable (fun z => fderiv ℝ f z v) (volume : Measure ℂ) ∧
      (∫ z : ℂ, fderiv ℝ f z v) = 0 := by
    have hd : Continuous (fun z => fderiv ℝ f z v) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdo (z : ℂ) (hz : z ∉ K) : fderiv ℝ f z v = 0 := by
      have hn : z ∈ Kᶜ := hz
      have he : f =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with w hw
        exact hoff w hw
      rw [he.fderiv_eq]
      simp
    have hdi : Integrable (fun z => fderiv ℝ f z v) (volume : Measure ℂ) :=
      hd.integrable_of_hasCompactSupport (support_compact hK hdo)
    refine ⟨hdi,?_⟩
    have he : (∫ z : ℂ, (1 : ℂ) * fderiv ℝ f z v) =
        -(∫ z : ℂ, fderiv ℝ (fun _ : ℂ => (1 : ℂ)) z v * f z) := by
      refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := (volume : Measure ℂ)) (f := fun _ : ℂ => (1 : ℂ)) (g := f) (v := v)
        ?_ ?_ ?_ (fun _ _ => differentiableAt_const _) (fun z _ => hf.differentiable (by simp) z)
      · simp
      · simpa only [one_mul] using hdi
      · simpa only [one_mul] using hfi
    simpa using he
  simp only [dbar,smul_eq_mul]
  rw [integral_const_mul, integral_add (dir 1).1 ((dir I).1.const_mul I),
    (dir 1).2, integral_const_mul, (dir I).2,mul_zero,add_zero,mul_zero]

private lemma dbar_extension {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : ℂ → ℂ} (hf : ∀ z ∈ U, ContDiffAt ℝ 1 f z)
    (hoff : ∀ z ∈ U, z ∉ K → f z = 0) :
    (∫ z in U, dbar f z) = 0 := by
  let F := U.indicator f
  have hF (z : ℂ) (hz : z ∈ U) : F =ᶠ[𝓝 z] f := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy _
  have h0 (z : ℂ) (hz : z ∉ K) : F z = 0 := by
    by_cases h : z ∈ U
    · exact (hF z h).eq_of_nhds.trans (hoff z h hz)
    · exact Set.indicator_of_notMem h _
  have hn (z : ℂ) (hz : z ∉ U) : F =ᶠ[𝓝 z] fun _ => 0 := by
    have hc : z ∈ Kᶜ := fun h => hz (hKU h)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hc] with y hy
    exact h0 y hy
  have hs : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf z hz).congr_of_eventuallyEq (hF z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (hn z hz)
  have hd : U.indicator (dbar f) = dbar F := by
    funext z
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz,dbar_congr (hF z hz)]
    · rw [Set.indicator_of_notMem hz,dbar_congr (hn z hz)]
      simp [dbar]
  rw [← integral_indicator hU.measurableSet,hd]
  exact planar_stokes F hs hK h0


private lemma on_compact {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : ℂ → ℂ} (hf : ∀ z ∈ U, ContinuousAt f z)
    (hoff : ∀ z ∈ U, z ∉ K → f z = 0) :
    IntegrableOn f U := by
  let F := U.indicator f
  have h0 (z : ℂ) (hz : z ∉ K) : F z = 0 := by
    by_cases h : z ∈ U
    · exact (Set.indicator_of_mem h f).trans (hoff z h hz)
    · exact Set.indicator_of_notMem h _
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ U
    · apply (hf z hz).congr
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (Set.indicator_of_mem hw f).symm
    · have hn : z ∈ Kᶜ := fun h => hz (hKU h)
      apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with w hw
      exact (h0 w hw).symm
  exact (integrable_indicator_iff hU.measurableSet).mp
    (hc.integrable_of_hasCompactSupport (support_compact hK h0))

private lemma local_restrict {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hv : V ⊆ U)
    {f : ℂ → ℂ} (hoff : ∀ z ∈ U, z ∉ V → f z = 0) :
    (∫ z in U, f z) = ∫ z in V, f z := by
  have he : U.indicator f = V.indicator f := by
    funext z
    by_cases h : z ∈ V
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hv h)]
    rw [Set.indicator_of_notMem h]
    by_cases hu : z ∈ U
    · rw [Set.indicator_of_mem hu,hoff z hu h]
    exact Set.indicator_of_notMem hu _
  rw [← integral_indicator hU.measurableSet,← integral_indicator hV.measurableSet,he]

private lemma complex_pull {g f : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hd : DifferentiableAt ℂ (deriv g) z) (hf : DifferentiableAt ℝ f (g z)) :
    dbar (fun w => deriv g w * f (g w)) z = |(fderiv ℝ g z).det| • dbar f (g z) := by
  have hc : DifferentiableAt ℝ (f ∘ g) z := hf.comp z (hg.restrictScalars ℝ)
  change dbar (fun w => deriv g w * (f ∘ g) w) z = _
  rw [dbar_mul (hd.restrictScalars ℝ) hc, dbar_hol hd, zero_mul, zero_add,
    dbar_comp hg hf, hol_abs_det hg]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im] <;> ring

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ} (e : CurveFrames O J)
  (ρ : ι → S → ℂ)
  (hρ : ∀ i k, ContDiffOn ℝ ∞ (ρ k ∘ (e.chart i).symm) (e.chart i).target)
  (hs : ∀ i, tsupport (ρ i) ⊆ O i)
  (a : ι → ℂ → ℂ) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (e.chart i).target)

private def cut (i k : ι) (z : ℂ) := ρ k ((e.chart i).symm z) * a i z
private def entry (i k j : ι) (z : ℂ) := ρ k ((e.chart i).symm z) * dbar (cut e ρ a i j) z

include hρ ha in
private lemma cut_smooth (i k : ι) (z : ℂ) (hz : z ∈ (e.chart i).target) :
    ContDiffAt ℝ 1 (cut e ρ a i k) z := by
  have hn := (e.chart i).open_target.mem_nhds hz
  exact (((hρ i k).contDiffAt hn).mul ((ha i).contDiffAt hn)).of_le (by simp)

omit [ChartedSpace ℂ S] in
private lemma zero_of_not_support {i : ι} {s : S} (h : s ∉ tsupport (ρ i)) : ρ i s = 0 := by
  by_contra hn
  exact h (subset_closure (show s ∈ Function.support (ρ i) from hn))

private lemma cut_vanish (i k : ι) (z : ℂ) (hz : z ∈ (e.chart i).target)
    (hh : (e.chart i).symm z ∉ tsupport (ρ k)) : dbar (cut e ρ a i k) z = 0 := by
  have hc := (e.chart i).continuousAt_symm hz
  have hn : (e.chart i).symm z ∈ (tsupport (ρ k))ᶜ := hh
  have he : cut e ρ a i k =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hc.preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with w hw
    rw [cut,zero_of_not_support ρ (show (e.chart i).symm w ∉ tsupport (ρ k) from hw),zero_mul]
  rw [dbar_congr he]
  simp [dbar]

variable (he : ∀ i j s, s ∈ O i → s ∈ O j →
    a i (e.chart i s) = J i j s 1 * a j (e.chart j s))

private def changeChart (i j : ι) := (e.chart i).symm.trans (e.chart j)

private lemma change_diff (i j : ι) (z : ℂ) (hz : z ∈ (changeChart e i j).source) :
    DifferentiableAt ℂ (changeChart e i j) z := by
  let x := (e.chart i).symm z
  have hi : x ∈ O i := by change x ∈ (O i : Set S); rw [← e.source]; exact (e.chart i).map_target hz.1
  have hj : x ∈ O j := by change x ∈ (O j : Set S); rw [← e.source]; exact hz.2
  have h := e.in_chart hi ((e.hol j).mdifferentiableAt ((O j).isOpen.mem_nhds hj))
  rw [(e.chart i).right_inv hz.1] at h
  exact h

include he in
private lemma cut_pull (i j k : ι) (z : ℂ) (hz : z ∈ (changeChart e i j).source) :
    cut e ρ a i k z = deriv (changeChart e i j) z * cut e ρ a j k (changeChart e i j z) := by
  let x := (e.chart i).symm z
  have hi : x ∈ O i := by change x ∈ (O i : Set S); rw [← e.source]; exact (e.chart i).map_target hz.1
  have hj : x ∈ O j := by change x ∈ (O j : Set S); rw [← e.source]; exact hz.2
  have hx : e.chart i x = z := (e.chart i).right_inv hz.1
  have hx' : (e.chart j).symm (changeChart e i j z) = x := (e.chart j).left_inv hz.2
  have ha := he i j x hi hj
  rw [e.change i j x hi hj,hx,fderiv_apply_one_eq_deriv] at ha
  unfold cut
  rw [hx',ha]
  change ρ k x * (deriv (changeChart e i j) z * a j (e.chart j x)) =
    deriv (changeChart e i j) z * (ρ k x * a j (e.chart j x))
  exact mul_left_comm _ _ _

include hρ hs ha he in
private lemma entry_transfer (i j : ι) :
    (∫ z in (e.chart i).target, entry e ρ a i i j z) =
      ∫ z in (e.chart j).target, entry e ρ a j i j z := by
  let g := changeChart e i j
  have hi : g.source ⊆ (e.chart i).target := fun _ h => h.1
  have hj : g.target ⊆ (e.chart j).target := fun _ h => h.1
  have ht : DifferentiableOn ℂ g g.source := fun z hz =>
    (change_diff e i j z hz).differentiableWithinAt
  have hd : ∀ z ∈ g.source, HasFDerivWithinAt g (fderiv ℝ g z) g.source z :=
    fun z hz => ((change_diff e i j z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hleft (z : ℂ) (hz : z ∈ (e.chart i).target) (ho : z ∉ g.source) :
      entry e ρ a i i j z = 0 := by
    have h : (e.chart i).symm z ∉ tsupport (ρ j) := fun h => ho ⟨hz,e.mem (hs j h)⟩
    rw [entry,cut_vanish e ρ a i j z hz h,mul_zero]
  have hright (z : ℂ) (hz : z ∈ (e.chart j).target) (ho : z ∉ g.target) :
      entry e ρ a j i j z = 0 := by
    have h : (e.chart j).symm z ∉ tsupport (ρ i) := fun h => ho ⟨hz,e.mem (hs i h)⟩
    rw [entry,zero_of_not_support ρ h,zero_mul]
  rw [local_restrict (e.chart i).open_target g.open_source hi hleft,
    local_restrict (e.chart j).open_target g.open_target hj hright]
  calc
    _ = ∫ z in g.source, |(fderiv ℝ g z).det| • entry e ρ a j i j (g z) := by
      apply setIntegral_congr_fun g.open_source.measurableSet
      intro z hz
      have heq : cut e ρ a i j =ᶠ[𝓝 z] fun w => deriv g w * cut e ρ a j j (g w) :=
        Filter.eventually_of_mem (g.open_source.mem_nhds hz) (fun w hw => cut_pull e ρ a he i j j w hw)
      have hdz := ((ht.analyticOnNhd g.open_source) z hz).deriv.differentiableAt
      have hsm := cut_smooth e ρ hρ a ha j j (g z) (hj (g.map_source hz))
      have hc : (e.chart j).symm (g z) = (e.chart i).symm z := (e.chart j).left_inv hz.2
      change entry e ρ a i i j z = |(fderiv ℝ g z).det| • entry e ρ a j i j (g z)
      unfold entry
      rw [hc,dbar_congr heq,
        complex_pull (g:=g) (change_diff e i j z hz) hdz (hsm.differentiableAt (by simp)),
        mul_smul_comm]
    _ = ∫ z in g '' g.source, entry e ρ a j i j z := by
      symm
      apply integral_image_eq_integral_abs_det_fderiv_smul
      all_goals first | exact g.open_source.measurableSet | exact hd | exact g.injOn
    _ = _ := by rw [g.image_source_eq_target]

variable [CompactSpace S]

include hs in
private lemma image_support (i : ι) :
    IsCompact (e.chart i '' tsupport (ρ i)) ∧
    e.chart i '' tsupport (ρ i) ⊆ (e.chart i).target := by
  have hi : tsupport (ρ i) ⊆ (e.chart i).source := fun _ h => e.mem (hs i h)
  refine ⟨(isClosed_tsupport _).isCompact.image_of_continuousOn
    ((e.chart i).continuousOn.mono hi),?_⟩
  rintro _ ⟨s,h,rfl⟩
  exact (e.chart i).map_source (hi h)

include hρ hs ha in
private lemma integ_entry (i k j : ι) (h : i = k ∨ i = j) :
    IntegrableOn (entry e ρ a i k j) (e.chart i).target := by
  have hK := image_support e ρ hs i
  apply on_compact (e.chart i).open_target hK.1 hK.2
  · intro z hz
    exact ((hρ i k).contDiffAt ((e.chart i).open_target.mem_nhds hz)).continuousAt.mul
      (continuous_dbar (cut_smooth e ρ hρ a ha i j z hz))
  · intro z hz ho
    have hh : (e.chart i).symm z ∉ tsupport (ρ i) :=
      fun h => ho ⟨_,h,(e.chart i).right_inv hz⟩
    rcases h with rfl|rfl
    · rw [entry,zero_of_not_support ρ hh,zero_mul]
    · rw [entry,cut_vanish e ρ a _ _ z hz hh,mul_zero]

include hρ hs ha in
/-- Each chart contribution is integrable even for an unbounded coordinate target. -/
theorem curveScalarIntegrable (i : ι) :
    IntegrableOn (fun z => ρ i ((e.chart i).symm z) * LocalDolbeault.dbar (a i) z 1)
      (e.chart i).target := by
  simp only [scalar_dbar_one]
  have hK := image_support e ρ hs i
  apply on_compact (e.chart i).open_target hK.1 hK.2
  · intro z hz
    have hn := (e.chart i).open_target.mem_nhds hz
    exact ((hρ i i).contDiffAt hn).continuousAt.mul
      (continuous_dbar (((ha i).contDiffAt hn).of_le (by simp)))
  · intro z hz ho
    have hh : (e.chart i).symm z ∉ tsupport (ρ i) :=
      fun h => ho ⟨_,h,(e.chart i).right_inv hz⟩
    rw [zero_of_not_support ρ hh,zero_mul]

include hρ hs ha in
private lemma cut_zero (i : ι) :
    (∫ z in (e.chart i).target, dbar (cut e ρ a i i) z) = 0 := by
  have hK := image_support e ρ hs i
  refine dbar_extension (e.chart i).open_target hK.1 hK.2 (cut_smooth e ρ hρ a ha i i) ?_
  intro z hz ho
  have hh : (e.chart i).symm z ∉ tsupport (ρ i) :=
    fun h => ho ⟨_,h,(e.chart i).right_inv hz⟩
  rw [cut,zero_of_not_support ρ hh,zero_mul]

/-- Stokes for a smooth scalar canonical form on a compact complex curve,
in the chosen finite system of bundle charts. Each integral uses planar
Lebesgue measure in that chart. The partition may have complex values. -/
theorem curveScalarStokes [Fintype ι] (e : CurveFrames O J) (ρ : ι → S → ℂ)
    (hρ : ∀ i k, ContDiffOn ℝ ∞ (ρ k ∘ (e.chart i).symm) (e.chart i).target)
    (hs : ∀ i, tsupport (ρ i) ⊆ O i) (hsum : ∀ s, ∑ i, ρ i s = 1)
    (a : ι → ℂ → ℂ) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (e.chart i).target)
    (he : ∀ i j s, s ∈ O i → s ∈ O j →
      a i (e.chart i s) = J i j s 1 * a j (e.chart j s)) :
    (∑ i, ∫ z in (e.chart i).target,
      ρ i ((e.chart i).symm z) * LocalDolbeault.dbar (a i) z 1) = 0 := by
  have hsum' (i : ι) : (fun z => ∑ j, cut e ρ a i j z) = a i := by
    funext z
    simp only [cut,← Finset.sum_mul,hsum,one_mul]
  have h₁ (i : ι) : (∫ z in (e.chart i).target,
      ρ i ((e.chart i).symm z) * LocalDolbeault.dbar (a i) z 1) =
      ∑ j, ∫ z in (e.chart i).target, entry e ρ a i i j z := by
    rw [← integral_finsetSum Finset.univ (f := fun j => entry e ρ a i i j)
      (fun j _ => integ_entry e ρ hρ hs a ha i i j (Or.inl rfl))]
    apply setIntegral_congr_fun (e.chart i).open_target.measurableSet
    intro z hz
    have hd := (dbar_sum Finset.univ (cut e ρ a i) (z:=z)
      (fun j => (cut_smooth e ρ hρ a ha i j z hz).differentiableAt (by simp))).2
    rw [hsum' i] at hd
    simp only [scalar_dbar_one,entry,hd,Finset.mul_sum]
  have h₂ (j : ι) : (∑ i, ∫ z in (e.chart j).target, entry e ρ a j i j z) = 0 := by
    rw [← integral_finsetSum Finset.univ (f := fun i => entry e ρ a j i j)
      (fun i _ => integ_entry e ρ hρ hs a ha j i j (Or.inr rfl))]
    simp only [entry,← Finset.sum_mul,hsum,one_mul]
    exact cut_zero e ρ hρ hs a ha j
  calc
    _ = ∑ i, ∑ j, ∫ z in (e.chart j).target, entry e ρ a j i j z := by
      refine Finset.sum_congr rfl fun i _ => (h₁ i).trans ?_
      exact Finset.sum_congr rfl fun j _ => entry_transfer e ρ hρ hs a ha he i j
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => h₂ j

end ComplexFiberBundle.Cohomology.SerreDuality
end
