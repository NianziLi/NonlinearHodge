import ComplexFiberBundle.Geometry.HodgeVariation.HolLine

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
open DiskParametrix SurfaceMarking

set_option maxHeartbeats 2400000

private theorem positive_excluded {a : ℂ} {g : ℂ → ℂ} {n : ℤ}
    (hg : ContinuousAt g a) (hne : g a ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ n) (hn : 0 < n) : False := by
  have hc : ContinuousAt (fun z => (z - a) ^ n) a :=
    (continuousAt_zpow₀ (a - a) n (Or.inr hn.le)).comp (f := fun z => z - a)
      (continuousAt_id.sub continuousAt_const)
  have h₁ : Tendsto g (𝓝[≠] a) (𝓝 (g a)) := hg.continuousWithinAt
  have h₂ : Tendsto (fun z => (z - a) ^ n) (𝓝[≠] a) (𝓝 ((a - a) ^ n)) :=
    hc.continuousWithinAt
  have h := tendsto_nhds_unique (h₁.congr' he) h₂
  rw [sub_self,zero_zpow n hn.ne'] at h
  exact hne h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}
  (B : HolLine X ι) {n : X → ℤ} {f : ι → X → ℂ} (hf : B.Section n f)

include hf in
/-- A local coefficient continuous and nonzero at a point forces zero
order, independently of the convention at a pole. -/
theorem order_zero {i : ι} {x : X} (hi : x ∈ B.U i)
    (h : ContinuousAt (f i) x) (hne : f i x ≠ 0) : n x = 0 := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨g,hg,hu,he⟩ := hf.2 i x hi
  let r := fun z => f i (e.symm z) / g z
  have hc : ContinuousAt r (e x) := by
    have hh : ContinuousAt (f i) (e.symm (e x)) := by rwa [e.left_inv hx]
    exact (hh.comp (e.continuousAt_symm (e.map_source hx))).div hg.continuousAt hu
  have hr : r (e x) ≠ 0 := by
    unfold r
    rw [e.left_inv hx]
    exact div_ne_zero hne hu
  have hs : ∀ᶠ z in 𝓝[≠] (e x), r z = (z - e x) ^ n x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he,
      mem_nhdsWithin_of_mem_nhds (hg.continuousAt.eventually_ne hu)] with z hz hv ht
    exact (div_eq_iff ht).mpr (hv (Or.inl hz))
  rcases lt_trichotomy (n x) 0 with h₀|h₀|h₀
  · exfalso
    refine positive_excluded (hc.inv₀ hr) (inv_ne_zero hr) ?_ (neg_pos.mpr h₀)
    filter_upwards [hs] with z hz
    rw [zpow_neg]
    exact congrArg Inv.inv hz
  · exact h₀
  · exact (positive_excluded hc hr hs h₀).elim

include hf in
/-- Outside the center, the local meromorphic factorization gives
continuous nonzero coefficients throughout a punctured neighborhood. -/
theorem order_isolated (x : X) : ∀ᶠ y in 𝓝 x, y = x ∨ n y = 0 := by
  obtain ⟨i,hi⟩ := B.cover x
  obtain ⟨g,hg,hu,he⟩ := hf.2 i x hi
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have h₀ : ∀ᶠ y in 𝓝 x, y ≠ x → f i y = (e y - e x) ^ n x * g (e y) := by
    filter_upwards [e.open_source.mem_nhds hx,(e.continuousAt hx).eventually he] with y hy h ne
    have hne : e y ≠ e x := fun heq => ne (e.injOn hy hx heq)
    have hy' : f i (e.symm (e y)) = (e y - e x) ^ n x * g (e y) := h (Or.inl hne)
    rwa [e.left_inv hy] at hy'
  filter_upwards [(B.op i).mem_nhds hi,e.open_source.mem_nhds hx,
    (e.continuousAt hx).eventually hg.eventually_analyticAt,
    (e.continuousAt hx).eventually (hg.continuousAt.eventually_ne hu),
    h₀.eventually_nhds] with y hy hs ha hn hh
  by_cases heq : y = x
  · exact Or.inl heq
  right
  have hn' : e y - e x ≠ 0 := sub_ne_zero.mpr (fun h => heq (e.injOn hs hx h))
  have hc : ContinuousAt (fun z => (e z - e x) ^ n x * g (e z)) y :=
    ((continuousAt_zpow₀ _ (n x) (Or.inl hn')).comp (f := fun z => e z - e x)
      ((e.continuousAt hs).sub continuousAt_const)).mul
        (ha.continuousAt.comp (f := e) (e.continuousAt hs))
  refine order_zero B hf hy ?_ ?_
  · apply hc.congr
    filter_upwards [hh,(e.continuousAt hs).eventually_ne
      (show e y ≠ e x from sub_ne_zero.mp hn')] with z hz hne
    exact (hz (fun h => hne (congrArg e h))).symm
  · rw [hh.self_of_nhds heq]
    exact mul_ne_zero (zpow_ne_zero _ hn') hn

include hf in
theorem finite_section_support [CompactSpace X] :
    ∃ K : Finset X, ∀ x, n x ≠ 0 → x ∈ K := by
  classical
  obtain ⟨K,_,hK⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | y = x ∨ n y = 0})
    (fun x _ => order_isolated B hf x)
  refine ⟨K,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hK (mem_univ x))
  exact (Or.resolve_right (show x = y ∨ n x = 0 from he) hx).symm ▸ hy

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
end
