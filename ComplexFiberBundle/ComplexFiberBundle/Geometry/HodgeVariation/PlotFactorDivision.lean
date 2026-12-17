import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbitDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Interval Classical
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {x : E} {F h : E → ℂ}

open Asymptotics
omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem product_at_zero (hf : ContinuousAt F x) (hh : DifferentiableAt ℂ h x) (hz : h x = 0) :
    HasFDerivAt (fun z => h z * F z) (F x • fderiv ℂ h x) x := by
  have h₁ : (fun y => F y - F x) =o[𝓝 x] (fun _ => (1 : ℂ)) :=
    (isLittleO_one_iff ℂ).mpr (by
      simpa only [sub_self] using hf.tendsto.sub (tendsto_const_nhds (x := F x)))
  have h₂ := h₁.smul_isBigO hh.isBigO_sub
  have h₃ := hasFDerivAt_iff_isLittleO.mp (hh.hasFDerivAt.mul_const (F x))
  simp only [hz,sub_zero,one_smul,smul_eq_mul] at h₂
  apply hasFDerivAt_iff_isLittleO.mpr
  apply (h₂.add h₃).congr_left
  intro y
  simp only [hz]
  ring

/-- A fixed family of linear maps applied about a common center. -/
def path (L : E →L[ℂ] ℂ) (v : E) (t : ℝ) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E + ((t : ℂ) - 1) • L.smulRight v

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem path_cont (L : E →L[ℂ] ℂ) (v : E) : Continuous (path L v) := by
  unfold path
  fun_prop

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem path_eval (L : E →L[ℂ] ℂ) (v : E) (x z : E) (t : ℝ) :
    x + path L v t (z - x) = z + ((t : ℂ) - 1) • (L (z - x) • v) := by
  change x + ((z - x) + ((t : ℂ) - 1) • (L (z - x) • v)) = _
  abel

omit [CompleteSpace E] in
/-- The complex derivative of the average on normal line segments. -/
theorem average_diff (L : E →L[ℂ] ℂ) (v : E)
    (hF : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ F z) :
    DifferentiableAt ℂ (fun z => ∫ t : ℝ in 0..1, F (x + path L v t (z - x))) x := by
  let A := fun p : E × ℝ => x + path L v p.2 (p.1 - x)
  have ca : Continuous A := by
    have ha : Continuous (fun p : E × ℝ => path L v p.2) := (path_cont L v).comp continuous_snd
    unfold A
    fun_prop
  have da (t : ℝ) (z : E) : HasFDerivAt (fun y => A (y,t)) (path L v t) z := by
    have h₀ := ((path L v t).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)).const_add x
    exact h₀
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp hF
  have hn : ({x} : Set E) ×ˢ [[(0:ℝ),1]] ⊆ A ⁻¹' U := by
    rintro ⟨z,t⟩ ⟨hz,_⟩
    change z = x at hz
    simp [A,hz,hx]
  obtain ⟨V,W,hV,_,hxV,hw,hvw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc (ho.preimage ca) hn
  have ha (p : E × ℝ) (hp : p ∈ V ×ˢ [[(0:ℝ),1]]) : A p ∈ U :=
    hvw ⟨hp.1,hw hp.2⟩
  have hd (p : E × ℝ) (hp : p ∈ V ×ˢ [[(0:ℝ),1]]) : DifferentiableAt ℂ F (A p) := hu (ha p hp)
  have he (p : E × ℝ) (hp : p ∈ V ×ˢ [[(0:ℝ),1]]) :
      HasFDerivAt (fun y => F (A (y,p.2))) ((fderiv ℂ F (A p)).comp (path L v p.2)) p.1 :=
    (hd p hp).hasFDerivAt.comp p.1 (da _ _)
  apply (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := MeasureTheory.volume) (f := fun z t => F (A (z,t)))
    (a := 0) (b := 1) (hV.mem_nhds (hxV (mem_singleton x))) _ _ _).differentiableAt
  · intro p hp
    exact ((hd p hp).continuousAt.comp ca.continuousAt).continuousWithinAt
  · intro t ht z hz
    exact (he (z,t) ⟨hz,ht⟩).differentiableAt.differentiableWithinAt
  · have h : ContinuousOn (fun p => (fderiv ℂ F (A p)).comp (path L v p.2))
        (V ×ˢ [[(0:ℝ),1]]) := by
      intro p hp
      have hg : DifferentiableAt ℂ (fderiv ℂ F) (A p) :=
        differentiableAt_jacobian (mem_of_superset (ho.mem_nhds (ha p hp)) hu)
      exact ((hg.continuousAt.comp ca.continuousAt).clm_comp
        ((path_cont L v).comp continuous_snd).continuousAt).continuousWithinAt
    exact h.congr (fun p hp => (he p hp).fderiv)

omit [CompleteSpace E] in
theorem normal_division (L : E →L[ℂ] ℂ) (v : E) (hv : L v = 1)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt F z)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun y => L (y - x) * F y) z) :
    DifferentiableAt ℂ F x := by
  let g := fun z => L (z - x) * F z
  let u := fun y => fderiv ℂ g y v
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp (hf.and hg)
  have du (y : E) (hy : y ∈ U) : DifferentiableAt ℂ u y := by
    have hd : DifferentiableAt ℂ (fderiv ℂ g) y :=
      differentiableAt_jacobian ((ho.eventually_mem hy).mono fun _ hh => (hu hh).2)
    exact hd.clm_apply (differentiableAt_const _)
  apply (average_diff L v ((ho.eventually_mem hx).mono du)).congr_of_eventuallyEq
  let A := fun p : E × ℝ => x + path L v p.2 (p.1 - x)
  have ca : Continuous A := by
    have ha : Continuous (fun p : E × ℝ => path L v p.2) := (path_cont L v).comp continuous_snd
    unfold A
    fun_prop
  have hn : ({x} : Set E) ×ˢ [[(0:ℝ),1]] ⊆ A ⁻¹' U := by
    rintro ⟨z,t⟩ ⟨hz,_⟩
    change z = x at hz
    simp [A,hz,hx]
  obtain ⟨V,W,hV,_,hxV,hw,hvw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc (ho.preimage ca) hn
  filter_upwards [hV.mem_nhds (hxV (mem_singleton x)),ho.mem_nhds hx] with z hz hz'
  let b := fun t : ℝ => z + ((t:ℂ) - 1) • (L (z-x) • v)
  simp only [path_eval]
  change F z = ∫ t : ℝ in 0..1, u (b t)
  by_cases h : L (z-x) = 0
  · have dl : HasFDerivAt (fun y => L (y-x)) L z :=
      L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    have hg' : fderiv ℂ g z = F z • L := by
      have h' := product_at_zero (hu hz').1 dl.differentiableAt h
      rw [dl.fderiv] at h'
      exact h'.fderiv
    simp [u,b,h,hg',hv]
  · have hm (t : ℝ) (ht : t ∈ [[(0:ℝ),1]]) : b t ∈ U := by
      have hs : A (z,t) ∈ U := hvw ⟨hz,hw ht⟩
      change x + path L v t (z-x) ∈ U at hs
      rw [path_eval] at hs
      exact hs
    have db (t : ℝ) : HasDerivAt b (L (z-x) • v) t := by
      simpa [b] using (((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const 1).smul_const
        (L (z-x) • v)).const_add z
    have dgb (t : ℝ) (ht : t ∈ [[(0:ℝ),1]]) :
        HasDerivAt (g ∘ b) (L (z-x) * u (b t)) t := by
      have dh : DifferentiableAt ℂ g (b t) := (hu (hm t ht)).2
      have hd := (dh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (db t)
      change HasDerivAt (g ∘ b) (fderiv ℂ g (b t) (L (z-x) • v)) t at hd
      rw [map_smul] at hd
      exact hd
    have cb : ContinuousOn (fun t => L (z-x) * u (b t)) [[(0:ℝ),1]] :=
      fun t ht => (continuousAt_const.mul ((du _ (hm t ht)).continuousAt.comp
        (db t).continuousAt)).continuousWithinAt
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt dgb cb.intervalIntegrable
    have h₀ : g (b 0) = 0 := by
      have hh : b 0 - x = z - x - L (z-x) • v := by simp [b]; abel
      unfold g
      rw [hh,map_sub]
      simp [hv]
    have h₁ : b 1 = z := by simp [b]
    rw [intervalIntegral.integral_const_mul,Function.comp_apply,Function.comp_apply,h₀,sub_zero,h₁] at he
    exact mul_left_cancel₀ h he.symm

theorem holo_one {f : E → E} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ContDiffAt ℂ 1 f x := by
  obtain ⟨U,hU,oU,hx⟩ := _root_.mem_nhds_iff.mp hf
  exact ((differentiableOn_contDiffOn_complex oU
    (show DifferentiableOn ℂ f U from fun y hy =>
      (show DifferentiableAt ℂ f y from hU hy).differentiableWithinAt)).contDiffAt
        (oU.mem_nhds hx)).of_le (by simp)

theorem inverse_chart {f : E → E} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y)
    {e : E ≃L[ℂ] E} (he : HasFDerivAt f e.toContinuousLinearMap x) :
    ∃ u : E → E, u (f x) = x ∧ (∀ᶠ y in 𝓝 x, u (f y) = y) ∧
      (∀ᶠ y in 𝓝 (f x), f (u y) = y) ∧ (∀ᶠ y in 𝓝 (f x), DifferentiableAt ℂ u y) := by
  have c := holo_one hf
  let a := c.toOpenPartialHomeomorph f he one_ne_zero
  have h₁ : x ∈ a.source := c.mem_toOpenPartialHomeomorph_source he one_ne_zero
  have h₂ : f x ∈ a.target := c.image_mem_toOpenPartialHomeomorph_target he one_ne_zero
  refine ⟨c.localInverse he one_ne_zero,c.localInverse_apply_image he one_ne_zero,
    (a.open_source.eventually_mem h₁).mono fun y hy => a.left_inv hy,
    (a.open_target.eventually_mem h₂).mono fun y hy => a.right_inv hy,?_⟩
  have hn := (c.to_localInverse he one_ne_zero).eventually (by simp)
  exact hn.mono fun y hy => hy.differentiableAt one_ne_zero

theorem remove_simple_zero (hf : ∀ᶠ z in 𝓝 x, ContinuousAt F z)
    (hh : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ h z)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun y => h y * F y) z)
    (hz : h x = 0) {v₀ : E} (hv₀ : fderiv ℂ h x v₀ ≠ 0) :
    DifferentiableAt ℂ F x := by
  let L := fderiv ℂ h x
  let v := (L v₀)⁻¹ • v₀
  have hv : L v = 1 := by unfold v; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv₀]
  let f := fun z => z + (h z - L (z - x)) • v
  have hfx : f x = x := by simp [f,hz]
  have df : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z := by
    filter_upwards [hh] with z hd
    exact differentiableAt_id.add ((hd.sub (L.differentiableAt.comp z
      (differentiableAt_id.sub_const x))).smul_const v)
  have de : HasFDerivAt f (ContinuousLinearEquiv.refl ℂ E).toContinuousLinearMap x := by
    have dl : HasFDerivAt (fun z => L (z-x)) L x := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    have dh : HasFDerivAt h L x := hh.self_of_nhds.hasFDerivAt
    have d := (hasFDerivAt_id x).add ((dh.sub dl).smul_const v)
    convert d using 1
    · rfl
    · ext z
      simp
  obtain ⟨u,hu,hu₁,hu₂,du⟩ := inverse_chart df de
  rw [hfx] at hu hu₂ du
  have cu : Tendsto u (𝓝 x) (𝓝 x) := by
    have ht := du.self_of_nhds.continuousAt.tendsto
    rwa [hu] at ht
  have cf : ∀ᶠ z in 𝓝 x, ContinuousAt (F ∘ u) z := by
    filter_upwards [du,cu.eventually hf] with z h₁ h₂
    exact h₂.comp h₁.continuousAt
  have fg : (fun z => L (z-x) * (F ∘ u) z) =ᶠ[𝓝 x] (fun y => h y * F y) ∘ u := by
    filter_upwards [hu₂] with z he
    have hh' : L (z-x) = h (u z) := by
      calc
        _ = L (f (u z)-x) := by rw [he]
        _ = h (u z) := by simp only [f,map_sub,map_add,map_smul,smul_eq_mul,hv]; ring
    rw [hh']
    rfl
  have hnormal := normal_division L v hv cf (by
    filter_upwards [du,cu.eventually hg,fg.eventuallyEq_nhds] with z hd hc he
    exact (hc.comp z hd).congr_of_eventuallyEq he)
  have hb : DifferentiableAt ℂ (F ∘ u) (f x) := hfx.symm ▸ hnormal
  exact (hb.comp x de.differentiableAt).congr_of_eventuallyEq
    (hu₁.mono fun y hy => congrArg F hy.symm)

/-- If the only possible singularities of a continuous observable lie
on the zero locus of a holomorphic function, the same is true for the
zero locus of any directional derivative of that function. -/
theorem derivative_test {V : Set E} (ho : IsOpen V)
    (hf : ∀ z ∈ V, ContinuousAt F z)
    (hh : ∀ z ∈ V, DifferentiableAt ℂ h z)
    (hk : ∀ z ∈ V, h z ≠ 0 → DifferentiableAt ℂ F z)
    (v : E) (y : E) (hy : y ∈ V) (hv : fderiv ℂ h y v ≠ 0) :
    DifferentiableAt ℂ F y := by
  by_cases ht : h y = 0
  · apply remove_simple_zero ((ho.eventually_mem hy).mono hf)
      ((ho.eventually_mem hy).mono hh) _ ht hv
    filter_upwards [ho.mem_nhds hy] with z hz
    by_cases hz' : h z = 0
    · exact (product_at_zero (hf z hz) (hh z hz) hz').differentiableAt
    · exact (hh z hz).mul (hk z hz hz')
  · exact hk y hy ht

theorem zero_set_extension (hf : ∀ᶠ z in 𝓝 x, ContinuousAt F z)
    (hh : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ h z)
    (hn : ∃ᶠ z in 𝓝 x, h z ≠ 0)
    (hk : ∀ᶠ z in 𝓝 x, h z ≠ 0 → DifferentiableAt ℂ F z) :
    DifferentiableAt ℂ F x := by
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (hf.and (hh.and hk))
  have hs : ContDiffOn ℂ ∞ h (ball x r) :=
    differentiableOn_contDiffOn_complex isOpen_ball
      (fun y hy => ((hU hy).2.1).differentiableWithinAt)
  have ds (n : ℕ) (y : E) (hy : y ∈ ball x r) :
      DifferentiableAt ℂ (iteratedFDeriv ℂ n h) y :=
    (hs.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  have D (n : ℕ) (m : Fin n → E) (y : E) (hy : y ∈ ball x r)
      (hm : iteratedFDeriv ℂ n h y m ≠ 0) : DifferentiableAt ℂ F y := by
    induction n generalizing y with
    | zero =>
      apply (hU hy).2.2
      simpa only [iteratedFDeriv_zero_apply] using hm
    | succ n ih =>
      rw [(ds n y hy).iteratedFDeriv_succ_apply_left'] at hm
      refine derivative_test isOpen_ball (fun _ hz => (hU hz).1)
        (h := fun z => iteratedFDeriv ℂ n h z (Fin.tail m)) ?_
        (ih (Fin.tail m)) (m 0) y hy hm
      intro z hz
      exact (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (Fin.tail m)).differentiableAt.comp z (ds n z hz)
  by_contra bad
  obtain ⟨y,hy,hy'⟩ := (hn.and_eventually (ball_mem_nhds x hr)).exists
  let v := y - x
  have hv : ‖v‖ < r := by simpa only [v,← dist_eq_norm] using (mem_ball.mp hy')
  have H := NonlinearHodge.PaperGeometry.MultiComplex.hasSum_line hs hv
  have hm (n : ℕ) : iteratedFDeriv ℂ n h x (fun _ => v) = 0 :=
    by_contradiction fun hne => bad (D n _ x (mem_ball_self hr) hne)
  simp only [hm,smul_zero] at H
  have hx := H.unique hasSum_zero
  exact hy (by simpa [v] using hx)

end ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
