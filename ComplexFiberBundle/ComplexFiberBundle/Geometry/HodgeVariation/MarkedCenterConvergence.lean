import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCenterCharts

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates
open SurfaceMarking SurfaceMarking.MarkedSeparation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v

variable {S : Type v} [TopologicalSpace S] {B κ α : Type*} [TopologicalSpace B]
  {D : Charts S (Fin 2 → ℝ) κ} {N : ComplexBase B}
  {c : B → α → OpenPartialHomeomorph S ℂ} (h : MarkedCoordinates N D c)
  [CompactSpace S] [T2Space S] {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
  {ι : Type*} {p : Filter ι} {a b : ι → B} {t : B}
  (ha : Tendsto a p (𝓝 t)) (hb : Tendsto b p (𝓝 t))
  (σ : ι → S ≃ₜ S)
  (hf : ∀ᶠ n in p, HolIn c (a n) (b n) (σ n))
  (hi : ∀ᶠ n in p, HolIn c (b n) (a n) (σ n).symm)
  (hm : ∀ᶠ n in p, (⟨σ n,(σ n).continuous⟩ : C(S,S)).Homotopic (ContinuousMap.id S))

include h hg h2 ha hb hf hi hm

/-- The compact-open limit on the fixed surface. Localize the base in
its own complex chart, so the parameter space need not be metrizable. -/
theorem center_limit :
    Tendsto (fun i => (⟨σ i,(σ i).continuous⟩ : C(S,S))) p (𝓝 (ContinuousMap.id S)) := by
  classical
  let _ : ChartedSpace ℂ S := h.fiberCharts t
  let _ := RadialMark.smoothCharts S
  let e := N.c t
  let q : e.target → B := fun z => e.symm z.val
  have hq : Continuous q := e.symm.continuousOn.domRestrict
  let θ (v : B) : e.target :=
    if h : v ∈ e.source then ⟨e v,e.map_source h⟩ else ⟨e t,e.map_source (N.mem t)⟩
  have hθ (v : B) (hv : v ∈ e.source) : (θ v).val = e v := by simp [θ,hv]
  have hθ' (v : B) (hv : v ∈ e.source) : q (θ v) = v := by
    change e.symm (θ v).val = v
    rw [hθ v hv,e.left_inv hv]
  have hcont : ContinuousAt θ t := by
    apply tendsto_subtype_rng.mpr
    rw [hθ t (N.mem t)]
    apply (e.continuousAt (N.mem t)).tendsto.congr'
    filter_upwards [e.open_source.mem_nhds (N.mem t)] with v hv using (hθ v hv).symm
  apply marked_center_limit (h.markedCurve ∘ q) hg h2 (h.moving_pullback hq)
    (hcont.tendsto.comp ha) (hcont.tendsto.comp hb) σ _ _ hm
  · filter_upwards [hf,ha.eventually (e.open_source.eventually_mem (N.mem t)),
      hb.eventually (e.open_source.eventually_mem (N.mem t))] with n hn h₁ h₂
    apply h.holomorphic
    simpa only [Function.comp_apply,hθ' (a n) h₁,hθ' (b n) h₂] using hn
  · filter_upwards [hi,ha.eventually (e.open_source.eventually_mem (N.mem t)),
      hb.eventually (e.open_source.eventually_mem (N.mem t))] with n hn h₁ h₂
    apply h.holomorphic
    simpa only [Function.comp_apply,hθ' (a n) h₁,hθ' (b n) h₂] using hn

theorem center_joint (x : S) :
    Tendsto (fun w : ι × S => σ w.1 w.2) (p ×ˢ 𝓝 x) (𝓝 x) := by
  have hl := h.center_limit hg h2 ha hb σ hf hi hm
  have he := ((hl.comp (tendsto_fst : Tendsto (@Prod.fst ι S) (p ×ˢ 𝓝 x) p))).prodMk_nhds
    (tendsto_snd : Tendsto (@Prod.snd ι S) (p ×ˢ 𝓝 x) (𝓝 x))
  exact continuous_eval.continuousAt.tendsto.comp he

theorem center_mapsTo (x : S) (U : Set S) (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∀ᶠ i in p, MapsTo (σ i) V U := by
  obtain ⟨B,hB,V,hV,h'⟩ := mem_prod_iff.mp
    (h.center_joint hg h2 ha hb σ hf hi hm x hU)
  refine ⟨V,hV,?_⟩
  filter_upwards [hB] with i hBi
  exact fun x hx => h' (mk_mem_prod hBi hx)

theorem center_sequence {x : S} {s : ι → S} (hs : Tendsto s p (𝓝 x)) :
    Tendsto (fun i => σ i (s i)) p (𝓝 x) :=
  (h.center_joint hg h2 ha hb σ hf hi hm x).comp (tendsto_id.prodMk hs)

theorem center_coordinate (i j : α) (x : S) (hx : x ∈ (c t i).source)
    (hy : x ∈ (c t j).source) :
    (∀ᶠ w : ι × ℂ in p ×ˢ 𝓝 (c t i x),
      w.2 ∈ (c (a w.1) i).target ∧
      σ w.1 ((c (a w.1) i).symm w.2) ∈ (c (b w.1) j).source ∧
      DifferentiableAt ℂ ((c (b w.1) j) ∘ σ w.1 ∘ (c (a w.1) i).symm) w.2) ∧
    Tendsto (fun w : ι × ℂ => c (b w.1) j (σ w.1 ((c (a w.1) i).symm w.2)))
      (p ×ˢ 𝓝 (c t i x)) (𝓝 (c t j x)) := by
  have h₁ : Tendsto (fun w : ι × ℂ => (a w.1,w.2)) (p ×ˢ 𝓝 (c t i x)) (𝓝 (t,c t i x)) :=
    (ha.comp tendsto_fst).prodMk_nhds tendsto_snd
  have h₂ : Tendsto (fun w : ι × ℂ => (c (a w.1) i).symm w.2) (p ×ˢ 𝓝 (c t i x)) (𝓝 x) := by
    have ht := (h.inverse_cont t i (c t i x) ((c t i).map_source hx)).tendsto.comp h₁
    simp only [Function.comp_def,(c t i).left_inv hx] at ht
    exact ht
  have h₃ : Tendsto (fun w : ι × ℂ => (b w.1,σ w.1 ((c (a w.1) i).symm w.2)))
      (p ×ˢ 𝓝 (c t i x)) (𝓝 (t,x)) :=
    (hb.comp tendsto_fst).prodMk_nhds
      ((h.center_joint hg h2 ha hb σ hf hi hm x).comp (tendsto_fst.prodMk h₂))
  refine ⟨?_,(h.cont j (t,x) hy).tendsto.comp h₃⟩
  filter_upwards [h₁.eventually ((h.hol.2.1 i).eventually_mem ((c t i).map_source hx)),
    h₃.eventually ((h.op j).eventually_mem hy),tendsto_fst.eventually hf] with w hw hw' hn
  refine ⟨hw,hw',?_⟩
  simpa only [(c (a w.1) i).right_inv hw] using hn i j _ ((c (a w.1) i).map_target hw) hw'

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates
end
