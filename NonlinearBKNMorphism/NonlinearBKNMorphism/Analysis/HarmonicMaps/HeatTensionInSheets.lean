import NonlinearBKNMorphism.Analysis.HarmonicMaps.EquivariantHeatSliceCompactness
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GroupHarmonicMetric

/-! The elliptic limit of the heat equation has zero tension in the preferred
sheets of the covering. We compare the Koszul formula, the metric contraction
in an orthonormal frame, and the pulled-back metric in sheet coordinates. -/

noncomputable section
open Filter Set NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent
namespace NzLean.NonlinearHarmonicMetrics.Definition515

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma metricDerivative {g : E → Bil E} {x : E}
    (hg : DifferentiableAt ℝ g x) (u v w : E) :
    fderiv ℝ (fun y => g y v w) x u = fderiv ℝ g x u v w := by
  let ev : Bil E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  exact DFunLike.congr_fun (ev.hasFDerivAt.comp x hg.hasFDerivAt).fderiv u

private lemma koszul_of_metric {g : E → Bil E} {x : E}
    (hg : DifferentiableAt ℝ g x) (hi : (g x).IsInvertible)
    {q : E → E → E → ℝ} (he : ∀ᶠ z in 𝓝 x, ∀ u v, q z u v = g z u v) :
    koszulAt q x (fun u v => metricChristoffel g x u v) := by
  have hd (u v w : E) : fderiv ℝ (fun y => q y v w) x u = fderiv ℝ g x u v w := by
    have h : (fun y => q y v w) =ᶠ[𝓝 x] fun y => g y v w :=
      he.mono fun _ h => h v w
    rw [h.fderiv_eq,metricDerivative hg]
  intro u v w
  rw [he.self_of_nhds,hd,hd,hd,isMetricChristoffelAt_metricChristoffel hi]
  ring

private lemma frame_basis {n : ℕ} {g : E → Bil E} {x : E} {e : Fin n → E}
    (he : SpatialFrame g x e) : ∃ b : Module.Basis (Fin n) ℝ E, ⇑b = e := by
  have hi : LinearIndependent ℝ e := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have h := congrArg (g x (e i)) hc
    rw [map_sum,map_zero,Finset.sum_eq_single i] at h
    · simpa only [map_smul,he.unit i,smul_eq_mul,mul_one] using h
    · intro j _ hj
      rw [map_smul,he.orth i j (Ne.symm hj),smul_zero]
    · simp
  have hs : ⊤ ≤ Submodule.span ℝ (range e) := by
    intro v _
    rw [← he.expand v]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
  exact ⟨Module.Basis.mk hi hs,Module.Basis.coe_mk hi hs⟩

private lemma zero_from_frame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → Bil E} {h : F → Bil F} {x : E} {f : E → F}
    {n : ℕ} {e : Fin n → E} (he : SpatialFrame g x e)
    (hg : DifferentiableAt ℝ g x) (hi : (g x).IsInvertible)
    (hh : DifferentiableAt ℝ h (f x)) (hj : (h (f x)).IsInvertible)
    {q : E → E → E → ℝ} (hq : ∀ᶠ z in 𝓝 x, ∀ u v, q z u v = g z u v)
    {r : F → F → F → ℝ} (hr : ∀ᶠ z in 𝓝 (f x), ∀ u v, r z u v = h z u v)
    (hf : ContDiffAt ℝ ∞ f x)
    (ht : (∑ i, covHess (metricChristoffel g) (metricChristoffel h) f x (e i) (e i)) = 0) :
    zeroTensionInCharts q r f x := by
  obtain ⟨b,hb⟩ := frame_basis he
  let a := fun i j : Fin n => if i = j then (1 : ℝ) else 0
  refine ⟨hf,n,b,a,_,_,?_,koszul_of_metric hg hi hq,koszul_of_metric hh hj hr,?_⟩
  · intro i j
    rw [hb]
    simp only [a,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      hq.self_of_nhds]
    split
    · subst j
      exact he.unit _
    · exact he.orth _ _ ‹_›
  · unfold HarmonicReduction.tension
    simp only [hb,a,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    exact ht

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The chart transitions in the heat metric give the derivatives used
to define the pairing in Definition 5.15. -/
lemma chartPairing_eq_metricInChart (g : M → Bil E) (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target) (u v : E) :
    chartPairing (fun y a b => g y a b) p z u v = metricInChart g p z u v := by
  let c := chartAt E p
  have h := (chartChange_hasFDerivAt (c.map_target hz)
    (mem_chart_source E (c.symm z))).fderiv
  rw [c.right_inv hz] at h
  change g (c.symm z) (fderiv ℝ (chartAt E (c.symm z) ∘ c.symm) z u)
    (fderiv ℝ (chartAt E (c.symm z) ∘ c.symm) z v) = _
  rw [h]
  rfl

end Comparison

universe u

section Cover

variable (S : ComplexManifold.{u}) [NormedSpace ℝ S.model]
    {D : Type u} [TopologicalSpace D] [ChartedSpace S.model D]
    {π : D → S.carrier}

omit [NormedSpace ℝ S.model] in
/-- Inverse coordinates on a sheet commute with the covering projection
on a neighborhood of the base coordinate. -/
private lemma sheet_project (hc : Continuous π)
    (hπ : ∀ d y, chartAt S.model d y = chartAt S.model (π d) (π y)) (d : D) :
    ∀ᶠ z in 𝓝 (chartAt S.model d d), ContinuousAt (chartAt S.model d).symm z ∧
      π ((chartAt S.model d).symm z) = (chartAt S.model (π d)).symm z := by
  let c := chartAt S.model d
  let b := chartAt S.model (π d)
  have h0 := mem_chart_source S.model d
  have h1 := c.map_source h0
  have hm : π (c.symm (c d)) ∈ b.source := by
    rw [c.left_inv h0]
    exact mem_chart_source _ _
  have h := hc.continuousAt.comp (c.continuousAt_symm h1)
  filter_upwards [c.open_target.mem_nhds h1,h (b.open_source.mem_nhds hm)] with z hz hz'
  refine ⟨c.continuousAt_symm hz,?_⟩
  have he : b (π (c.symm z)) = z := (hπ d (c.symm z)).symm.trans (c.right_inv hz)
  exact (b.left_inv hz').symm.trans (congrArg b.symm he)

variable [IsManifold 𝓘(ℝ,S.model) ∞ D]

private lemma sheet_pairing (hc : Continuous π)
    (hπ : ∀ d y, chartAt S.model d y = chartAt S.model (π d) (π y))
    {g : D → Bil S.model} {k : S.carrier → S.model → S.model → ℝ}
    (hk : ∀ d u v, g d u v = k (π d) u v) (d : D) :
    ∀ᶠ z in 𝓝 (chartAt S.model d d), ∀ u v,
      chartPairing k (π d) z u v = metricInChart g d z u v := by
  let c := chartAt S.model d
  let b := chartAt S.model (π d)
  have hm := c.map_source (mem_chart_source S.model d)
  have he := sheet_project S hc hπ d
  filter_upwards [c.open_target.mem_nhds hm,he,he.eventually_nhds] with z hz h1 h2
  have h3 : π (c.symm z) = b.symm z := h1.2
  have he' : (fun w => chartAt S.model (c.symm z) (c.symm w)) =ᶠ[𝓝 z]
      (fun w => chartAt S.model (b.symm z) (b.symm w)) := by
    filter_upwards [h2] with w hw
    exact (hπ _ _).trans (by rw [h3]; exact congrArg (chartAt S.model (b.symm z)) hw.2)
  intro u v
  rw [← chartPairing_eq_metricInChart g d hz]
  unfold chartPairing
  dsimp only
  rw [hk,he'.fderiv_eq,h3]

end Cover

/-- A smooth map whose metric tension vanishes in the heat-flow convention
satisfies the sheetwise harmonic equation with the Kähler metric on the base. -/
theorem harmonicInSheets_of_metricTension (S : ComplexManifold.{u})
    [InnerProductSpace ℝ S.model] [FiniteDimensional ℝ S.model]
    {D : Type u} [TopologicalSpace D] [ChartedSpace S.model D]
    [IsManifold 𝓘(ℝ,S.model) ∞ D]
    {π : D → S.carrier} (hc : Continuous π)
    (hπ : ∀ d y, chartAt S.model d y = chartAt S.model (π d) (π y))
    {ωS : S.carrier → Bil S.model} {g : D → Bil S.model}
    (hg : IsSmoothRiemannianMetric S.model g)
    (he : ∀ d u v, g d u v = ωS (π d) u (Complex.I • v))
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {P : Type*} [TopologicalSpace P] [ChartedSpace W P] [IsManifold 𝓘(ℝ,W) ∞ P]
    {m : P → Bil W} (hm : IsSmoothRiemannianMetric W m)
    {v : D → P} (hv : ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,W) ∞ v)
    (ht : ∀ d, metricTension hg m v d = 0) : harmonicInSheets S π ωS m v := by
  refine ⟨hv.continuous,?_⟩
  intro d
  let c := chartAt S.model d
  let r := chartAt W (v d)
  let f : S.model → W := fun z => r (v (c.symm z))
  have hd := mem_chart_source S.model d
  have hx := mem_chart_source W (v d)
  have h0 : f (c d) = r (v d) := by unfold f; rw [c.left_inv hd]
  have h1 : (chartAt S.model (π d)) (π d) = c d := (hπ d d).symm
  dsimp only
  rw [h1]
  refine ⟨c.symm,c.left_inv hd,sheet_project S hc hπ d,?_⟩
  have hf : ContDiffAt ℝ ∞ f (c d) := by
    have hy : v (c.symm (c d)) ∈ r.source := by rw [c.left_inv hd]; exact hx
    exact slice_chart_smooth hv d (v d) (c d) (c.map_source hd) hy
  have ha : DifferentiableAt ℝ (metricInChart m (v d)) (f (c d)) := by
    rw [h0]
    exact (metricInChart_at_center hm _).differentiableAt (by simp)
  have hi : (metricInChart m (v d) (f (c d))).IsInvertible := by
    rw [h0]
    exact metricInChart_isInvertible m hm.2.1 hx
  have hr : ∀ᶠ z in 𝓝 (f (c d)), ∀ a b,
      chartPairing (fun y u w => m y u w) (v d) z a b = metricInChart m (v d) z a b := by
    rw [h0]
    filter_upwards [r.open_target.mem_nhds (r.map_source hx)] with z hz
    exact chartPairing_eq_metricInChart m (v d) hz
  exact zero_from_frame (metricFrame_spec hg d)
    ((metricInChart_at_center hg d).differentiableAt (by simp))
    (metricInChart_isInvertible g hg.2.1 hd) ha hi
    (sheet_pairing S hc hπ (k := fun s u w => ωS s u (Complex.I • w)) he d)
    hr hf (ht d)

end NzLean.NonlinearHarmonicMetrics.Definition515
end
