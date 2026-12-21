import NonlinearBKNMorphism.Geometry.Subfibrations.ParameterHadamard

/-!
# Hadamard coefficients uniform in a noncompact parameter

The admissible ball is chosen using only the chart in the second
variable. Every parameter value therefore shares the same neighborhood
of validity. The coefficient is extended by zero off the chosen
neighborhood, keeping every parameter slice smooth.
-/

noncomputable section

open Filter Metric Set MeasureTheory
open scoped Manifold ContDiff Topology Interval

namespace NonlinearBKNMorphism.Subfibrations.ParameterHadamard

variable {D R V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A fixed convex domain gives a factorization for any two endpoints
in that domain. -/
theorem average_eq_on {U : Set D} (hc : Convex ℝ U) {f : D → R}
    (hf : ∀ v ∈ U, ContDiffAt ℝ ∞ f v) {p : D × D} (h₁ : p.1 ∈ U) (h₂ : p.2 ∈ U) :
    f p.2 = f p.1 + average f p (p.2 - p.1) := by
  let γ := fun t : ℝ => p.1 + t • (p.2 - p.1)
  have hm (t : ℝ) : HasDerivAt γ (p.2 - p.1) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (p.2 - p.1)).const_add p.1)
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (1 : ℕ) f (γ t) :=
    (hf _ (hc.add_smul_sub_mem h₁ h₂ ht)).of_le (by simp)
  let G := fun t => fderiv ℝ f (γ t)
  have hG : ContinuousOn G (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (((hγ t ht).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (hm t).continuousAt).continuousWithinAt
  have di (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (f ∘ γ) (G t (p.2 - p.1)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    exact ((hγ t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hm t)
  have hi : IntervalIntegrable (fun t => G t (p.2 - p.1)) volume 0 1 :=
    (hG.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt di hi
  rw [intervalIntegral.integral_of_le zero_le_one] at e
  have hint : IntegrableOn G (Ioc (0 : ℝ) 1) := hG.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change f p.2 = f p.1 + (∫ t in Ioc (0 : ℝ) 1, G t) (p.2 - p.1)
  rw [ContinuousLinearMap.integral_apply hint,e]
  simp [γ]

omit [CompleteSpace R] in
private theorem partial_regular {G : V × D → R} {U : Set (V × D)} (ho : IsOpen U)
    (hG : ∀ q ∈ U, ContDiffAt ℝ ∞ G q) {p : V × D} (hp : p ∈ U) :
    ContDiffAt ℝ ∞ (fun q : V × D => fderiv ℝ (fun w => G (q.1,w)) q.2) p := by
  have h := ((hG p hp).fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ V D))
  apply h.congr_of_eventuallyEq
  filter_upwards [ho.eventually_mem hp] with q hq
  have d : HasFDerivAt (fun w : D => (q.1,w)) (ContinuousLinearMap.inr ℝ V D) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  exact (((hG q hq).differentiableAt (by simp)).hasFDerivAt.comp q.2 d).fderiv

omit [CompleteSpace R] in
private theorem family_on {Ω : Set V} {U : Set D} {b : D}
    (hΩ : IsOpen Ω) (ho : IsOpen U) (hc : Convex ℝ U) (hb : b ∈ U)
    {G : V × D → R} (hG : ∀ q ∈ Ω ×ˢ U, ContDiffAt ℝ ∞ G q) :
    ContDiffOn ℝ ∞ (fun q : V × D => average (fun w => G (q.1,w)) (b,q.2)) (Ω ×ˢ U) := by
  let F := fun q : V × D => fun t : ℝ =>
    fderiv ℝ (fun w => G (q.1,w)) (b + t • (q.2 - b))
  have hF : ContDiffOn ℝ ∞ F.uncurry ((Ω ×ˢ U) ×ˢ Icc (0 : ℝ) 1) := by
    intro q hq
    have hm : ContDiffAt ℝ ∞ (fun q : (V × D) × ℝ =>
        (q.1.1,b + q.2 • (q.1.2 - b))) q :=
      contDiffAt_fst.fst.prodMk (contDiffAt_const.add
        (contDiffAt_snd.smul (contDiffAt_fst.snd.sub contDiffAt_const)))
    have hp : (q.1.1,b + q.2 • (q.1.2 - b)) ∈ Ω ×ˢ U :=
      ⟨hq.1.1,hc.add_smul_sub_mem hb hq.1.2 hq.2⟩
    exact ((partial_regular (hΩ.prod ho) hG hp).comp q hm).contDiffWithinAt
  exact hF.parametric_integral (hΩ.prod ho) isCompact_Icc Ioc_subset_Icc_self
    (μ := volume) measure_Ioc_lt_top.ne

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) ∞ M]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {a : Y × M → R}

omit [CompleteSpace R] in
private theorem coefficient_smooth (y : M)
    (ha : ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,D)) 𝓘(ℝ,R) ∞ a)
    {U : Set D} (ho : IsOpen U) (hc : Convex ℝ U) (hy : chartAt D y y ∈ U)
    (ht : U ⊆ (chartAt D y).target) {p : Y × M}
    (hp : p.2 ∈ (chartAt D y).source) (hu : chartAt D y p.2 ∈ U) :
    ContMDiffAt (𝓘(ℝ,V).prod 𝓘(ℝ,D)) 𝓘(ℝ,D →L[ℝ] R) ∞
      (fun q : Y × M => factor D (fun z => a (q.1,z)) y q.2) p := by
  let d := chartAt D y
  let c := chartAt V p.1
  let G : V × D → R := fun q => a (c.symm q.1,d.symm q.2)
  have hG (q : V × D) (hq : q ∈ c.target ×ˢ U) : ContDiffAt ℝ ∞ G q := by
    have h₁ : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c.symm q.1 :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hq.1)
    have h₂ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ d.symm q.2 :=
      contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (ht hq.2))
    have d₁ : ContMDiffAt 𝓘(ℝ,V × D) 𝓘(ℝ,V) ∞ Prod.fst q :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have d₂ : ContMDiffAt 𝓘(ℝ,V × D) 𝓘(ℝ,D) ∞ Prod.snd q :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    exact contMDiffAt_iff_contDiffAt.mp ((ha _).comp q
      ((h₁.comp q d₁).prodMk (h₂.comp q d₂)))
  have hx : p.1 ∈ c.source := mem_chart_source _ _
  have hm : (c p.1,d p.2) ∈ c.target ×ˢ U := ⟨c.map_source hx,hu⟩
  have hd := (family_on c.open_target ho hc hy hG).contDiffAt
    ((c.open_target.prod ho).mem_nhds hm)
  have h₁ : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c p.1 :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
  have h₂ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ d p.2 :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hp)
  have h := (h₁.comp p contMDiffAt_fst).prodMk_space (h₂.comp p contMDiffAt_snd)
  have e := hd.comp_contMDiffAt (f := fun q : Y × M => (c q.1,d q.2)) (x := p) h
  apply e.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (c.open_source.eventually_mem hx)]
    with q hq
  change factor D (fun z => a (q.1,z)) y q.2 =
    factor D (fun z => a (c.symm (c q.1),z)) y q.2
  rw [c.left_inv hq]

/-- A uniform factorization over all of `Y`. No compactness of `Y` or
finite-dimensionality of the range is assumed. -/
theorem exists_function_factor (y : M)
    (ha : ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,D)) 𝓘(ℝ,R) ∞ a) :
    ∃ L : Y × M → D →L[ℝ] R,
      (∀ z, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,D →L[ℝ] R) ∞ (fun x => L (x,z))) ∧
      (∀ x, ContMDiffAt (𝓘(ℝ,V).prod 𝓘(ℝ,D)) 𝓘(ℝ,D →L[ℝ] R) ∞ L (x,y)) ∧
      ∀ᶠ z in 𝓝 y, ∀ x, a (x,z) = a (x,y) + L (x,z) (chartAt D y z - chartAt D y y) := by
  classical
  let d := chartAt D y
  have hy : y ∈ d.source := mem_chart_source _ _
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (d.open_target.mem_nhds (d.map_source hy))
  let U := ball (d y) r
  have hc : Convex ℝ U := convex_ball _ _
  have h₀ : d y ∈ U := mem_ball_self hr
  let W := d.source ∩ d ⁻¹' U
  have ho : IsOpen W := d.isOpen_inter_preimage isOpen_ball
  have hw : y ∈ W := ⟨hy,h₀⟩
  let F := fun q : Y × M => factor D (fun z => a (q.1,z)) y q.2
  let L := fun q : Y × M => if q.2 ∈ W then F q else 0
  have hL (p : Y × M) (hp : p.2 ∈ W) :
      ContMDiffAt (𝓘(ℝ,V).prod 𝓘(ℝ,D)) 𝓘(ℝ,D →L[ℝ] R) ∞ L p := by
    apply (coefficient_smooth y ha isOpen_ball hc h₀ ht (p := p) hp.1 hp.2).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (ho.eventually_mem hp)] with q hq
    exact ite_eq_left hq
  refine ⟨L,?_,fun x => hL (x,y) hw,?_⟩
  · intro z
    by_cases hz : z ∈ W
    · intro x
      exact (hL (x,z) hz).comp x (f := fun t => (t,z))
        (contMDiffAt_id.prodMk contMDiffAt_const)
    · simp only [L,ite_eq_right hz]
      exact contMDiff_const
  filter_upwards [ho.eventually_mem hw] with z hz
  intro x
  let f := fun w => a (x,d.symm w)
  have hf (w : D) (h : w ∈ U) : ContDiffAt ℝ ∞ f w := by
    have hi : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ d.symm w :=
      contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (ht h))
    exact contMDiffAt_iff_contDiffAt.mp ((ha _).comp w (contMDiffAt_const.prodMk hi))
  have e := average_eq_on (p := (d y,d z)) hc hf h₀ hz.2
  have h₁ : f (d y) = a (x,y) := by simp only [f,d.left_inv hy]
  have h₂ : f (d z) = a (x,z) := by simp only [f,d.left_inv hz.1]
  change f (d z) = f (d y) + F (x,z) (d z - d y) at e
  rw [h₁,h₂] at e
  simpa only [L,ite_eq_left hz] using e

end NonlinearBKNMorphism.Subfibrations.ParameterHadamard
