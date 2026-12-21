import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Comparing smooth functions with local squared Riemannian distance -/

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete

namespace NonlinearBKNMorphism.Schwarz

private theorem sqrt_speed {a b d ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε)
    (h : a ^ 2 ≤ 4 * b * d) : |a / (2 * Real.sqrt (b + ε))| ≤ Real.sqrt d := by
  have hpos : 0 < b + ε := by positivity
  have hs : 0 < 2 * Real.sqrt (b + ε) := by positivity
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hpos.le]
  have hd : d ≤ (Real.sqrt d) ^ 2 := by
    by_cases h : 0 ≤ d
    · exact (Real.sq_sqrt h).symm.le
    · exact (le_of_not_ge h).trans (sq_nonneg _)
  calc
    _ ≤ 4 * b * d := h
    _ ≤ 4 * b * (Real.sqrt d) ^ 2 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ 4 * (b + ε) * (Real.sqrt d) ^ 2 := by gcongr; linarith
    _ = _ := by ring

/-- Regularize the square root to integrate the gradient bound even through zeros. -/
private theorem sqrt_le_length (f d : ℝ → ℝ) (h0 : f 0 = 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f t ∧ 0 ≤ f t ∧
      (deriv f t) ^ 2 ≤ 4 * f t * d t) :
    ENNReal.ofReal (Real.sqrt (f 1)) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (d t)) := by
  let H := fun ε : ℝ => ENNReal.ofReal |Real.sqrt (f 1 + ε) - Real.sqrt ε|
  have hH : Continuous H := by
    exact ENNReal.continuous_ofReal.comp (show Continuous (fun ε => |Real.sqrt (f 1 + ε) - Real.sqrt ε|) by fun_prop)
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.sqrt (f 1)))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [H, abs_of_nonneg (Real.sqrt_nonneg _)] using hH.tendsto 0
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let v := fun t => Real.sqrt (f t + ε)
  have hp (t) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < f t + ε :=
    add_pos_of_nonneg_of_pos (hf t ht).2.1 hε
  have hv (t) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 1 v t :=
    ((hf t ht).1.add contDiffAt_const).sqrt (hp t ht).ne'
  have hc : ContinuousOn (deriv v) (Icc (0 : ℝ) 1) := fun t ht =>
    ((hv t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hint : Integrable (deriv v) (volume.restrict (Icc (0 : ℝ) 1)) :=
    hc.integrableOn_Icc
  have hi : ∫ t in (0 : ℝ)..1, deriv v t = v 1 - v 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact ((hv t ht).differentiableAt one_ne_zero).hasDerivAt
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at hi
  have hv0 : v 0 = Real.sqrt ε := by simp [v, h0]
  have he : H ε = ENNReal.ofReal ‖∫ t in Icc (0 : ℝ) 1, deriv v t‖ := by
    rw [hi, hv0, Real.norm_eq_abs]
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm (deriv v))).trans ?_
  rw [ofReal_integral_norm_eq_lintegral_eNorm hint]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  rw [Real.eNorm_eq_ofReal_abs]
  apply ENNReal.ofReal_le_ofReal
  have hd : HasDerivAt v (deriv f t / (2 * Real.sqrt (f t + ε))) t :=
    ((((hf t ht).1.differentiableAt one_ne_zero).hasDerivAt.add_const ε).sqrt (hp t ht).ne')
  rw [hd.deriv]
  exact sqrt_speed (hf t ht).2.1 hε (hf t ht).2.2

variable {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem chart_energy (g : M → E →L[ℝ] E →L[ℝ] ℝ) (p : M) {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ t) (hs : γ t ∈ (chartAt E p).source) :
    let u : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1
    let w := deriv (chartAt E p ∘ γ) t
    metricInChart g p (chartAt E p (γ t)) w w = g (γ t) u u := by
  intro u w
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight
      (show TangentSpace 𝓘(ℝ,E) (γ t) from u)) = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t := by
    refine DFunLike.ext _ _ (fun r => ?_)
    let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t
    change r • D 1 = D r
    rw [← map_smul, smul_eq_mul, mul_one]
  have hr : Set.range 𝓘(ℝ,E) = univ := Set.eq_univ_of_forall fun y => ⟨y,rfl⟩
  have hd := (hγ.mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [← he] at hd
  have ha : HasDerivAt (chartAt E p ∘ γ)
      (tangentCoordChange 𝓘(ℝ,E) (γ t) p (γ t) u) t :=
    (hasMFDerivAt_iff_chart_velocity hr hγ.continuousAt u).mp hd p (by rwa [extChartAt_source])
  unfold w
  rw [metricInChart_apply g hs, ha.deriv, chartTransition_leftInverse (mem_chart_source E _) hs]

/-- A constant-speed path staying inside the chart gives the reverse bound. -/
theorem dist_sq_le_of_path (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hd : letI := metricENorm g
          ∀ x y : M, edist x y = riemannianEDist 𝓘(ℝ,E) x y)
    (p : M) {q : M} {c : ℝ → E} (hc0 : c 0 = chartAt E p p)
    (hc1 : c 1 = chartAt E p q) (hq : q ∈ (chartAt E p).source)
    {k : ℝ} (hk : 0 ≤ k)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ c t ∧ c t ∈ (chartAt E p).target ∧
      metricInChart g p (c t) (deriv c t) (deriv c t) = k) :
    dist p q ^ 2 ≤ k := by
  let := metricENorm g
  have : ∀ y : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,E) y) := metricSMul g
  let e := chartAt E p
  let γ := e.symm ∘ c
  have h0 : γ 0 = p := by
    rw [show γ 0 = e.symm (c 0) from rfl, hc0]
    exact e.left_inv (mem_chart_source _ _)
  have h1 : γ 1 = q := by
    rw [show γ 1 = e.symm (c 1) from rfl, hc1]
    exact e.left_inv hq
  have hγ (t) (ht : t ∈ Icc (0 : ℝ) 1) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ t := by
    have h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e.symm e.target := contMDiffOn_chart_symm
    exact (h.contMDiffAt (e.open_target.mem_nhds (hc t ht).2.1)).comp t
      (contMDiffAt_iff_contDiffAt.mpr ((hc t ht).1.of_le (by simp)))
  have hl : edist p q ≤ ENNReal.ofReal (Real.sqrt k) := by
    rw [hd]
    have hm : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ (Icc (0 : ℝ) 1) :=
      fun t ht => (hγ t ht).contMDiffWithinAt
    refine (riemannianEDist_le_pathELength hm h0 h1 zero_le_one).trans ?_
    have he : (∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt k)) =
        ENNReal.ofReal (Real.sqrt k) := by
      rw [setLIntegral_const, Real.volume_Icc]
      simp
    rw [← he, pathELength_eq_lintegral_mfderiv_Icc]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have hs : γ t ∈ e.source := e.map_target (hc t ht).2.1
    have heq : e ∘ γ =ᶠ[𝓝 t] c := by
      filter_upwards [(hc t ht).1.continuousAt.eventually
        (e.open_target.eventually_mem (hc t ht).2.1)] with s hs
      exact e.right_inv hs
    have hu := chart_energy g p (hγ t ht) hs
    dsimp only at hu
    rw [show chartAt E p (γ t) = c t from heq.eq_of_nhds, heq.deriv_eq,
      (hc t ht).2.2] at hu
    exact le_of_eq (congrArg (fun a => ENNReal.ofReal (Real.sqrt a)) hu.symm)
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at hl
  exact (pow_le_pow_left₀ dist_nonneg hl 2).trans_eq (Real.sq_sqrt hk)

private theorem sqrt_le_pathELength (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (p : M) {U : Set E} {F : E → ℝ} (hf0 : F (chartAt E p p) = 0)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ F x ∧ 0 ≤ F x ∧
      ∀ w, (fderiv ℝ F x w) ^ 2 ≤ 4 * F x * metricInChart g p x w w)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ) (h0 : γ 0 = p)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt E p).source ∧ chartAt E p (γ t) ∈ U) :
    letI := metricENorm g
    ENNReal.ofReal (Real.sqrt (F (chartAt E p (γ 1)))) ≤ pathELength 𝓘(ℝ,E) γ 0 1 := by
  let := metricENorm g
  let a := chartAt E p ∘ γ
  let v := fun t => (show E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1)
  have hz : (F ∘ a) 0 = 0 := by simp only [Function.comp_apply, a, h0, hf0]
  apply sqrt_le_length (F ∘ a) (fun t => g (γ t) (v t) (v t)) hz
  intro t ht
  obtain ⟨hs,hu⟩ := hp t ht
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 (chartAt E p) (chartAt E p).source :=
    contMDiffOn_chart
  have ha : ContDiffAt ℝ 1 a t :=
    contMDiffAt_iff_contDiffAt.mp
      ((hc.contMDiffAt ((chartAt E p).open_source.mem_nhds hs)).comp t (hγ t))
  obtain ⟨hd,hn,hb⟩ := hf (a t) hu
  refine ⟨(hd.of_le (m := 1) (by simp)).comp t ha,hn,?_⟩
  have he := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (ha.differentiableAt one_ne_zero).hasDerivAt
  rw [he.deriv]
  have hm : metricInChart g p (a t) (deriv a t) (deriv a t) = g (γ t) (v t) (v t) :=
    chart_energy g p (hγ t) hs
  rw [← hm]
  exact hb _

/-- A local weak gradient bound implies a lower bound on squared distance.
Nearly minimizing paths between sufficiently close points remain in the chart. -/
theorem eventually_le_dist_sq (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hd : letI := metricENorm g
          ∀ x y : M, edist x y = riemannianEDist 𝓘(ℝ,E) x y)
    (p : M) {U : Set E} (ho : IsOpen U) (hp : chartAt E p p ∈ U)
    (_ht : U ⊆ (chartAt E p).target) {F : E → ℝ} (hf0 : F (chartAt E p p) = 0)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ F x ∧ 0 ≤ F x ∧
      ∀ w, (fderiv ℝ F x w) ^ 2 ≤ 4 * F x * metricInChart g p x w w) :
    ∀ᶠ q in 𝓝 p, F (chartAt E p q) ≤ dist p q ^ 2 := by
  let := metricENorm g
  have : ∀ y : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,E) y) := metricSMul g
  have hnear : ∀ᶠ y in 𝓝 p, y ∈ (chartAt E p).source ∧ chartAt E p y ∈ U :=
    ((chartAt E p).open_source.eventually_mem (mem_chart_source E p)).and
      (((chartAt E p).continuousAt (mem_chart_source E p)).eventually (ho.eventually_mem hp))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  by_contra! hlt
  have hdist : dist p q < Real.sqrt (F (chartAt E p q)) :=
    Real.lt_sqrt_of_sq_lt hlt
  have he : riemannianEDist 𝓘(ℝ,E) p q <
      min (ENNReal.ofReal r) (ENNReal.ofReal (Real.sqrt (F (chartAt E p q)))) := by
    rw [← hd, lt_min_iff, edist_lt_ofReal, edist_lt_ofReal]
    exact ⟨by rw [dist_comm]; exact hq, hdist⟩
  obtain ⟨γ,h0,h1,hγ,hl,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt he (zero_lt_one : (0 : ℝ) < 1)
  have hloc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      γ t ∈ (chartAt E p).source ∧ chartAt E p (γ t) ∈ U := by
    apply hball
    rw [dist_comm, ← edist_lt_ofReal, hd]
    have hh := riemannianEDist_le_pathELength
      (hγ.contMDiffOn (s := Icc 0 t)) h0 (rfl : γ t = γ t) ht.1
    exact hh.trans_lt ((pathELength_mono le_rfl ht.2).trans_lt (lt_min_iff.mp hl).1)
  have h := sqrt_le_pathELength g p hf0 hf hγ h0 hloc
  rw [h1] at h
  exact (not_le_of_gt (lt_min_iff.mp hl).2) h

end NonlinearBKNMorphism.Schwarz
