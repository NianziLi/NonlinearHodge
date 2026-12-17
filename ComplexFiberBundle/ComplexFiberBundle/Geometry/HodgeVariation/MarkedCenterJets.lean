import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCenterConvergence

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates
open SurfaceMarking SurfaceMarking.MarkedSeparation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v

/-- Weierstrass convergence when the domain of each map may vary.
Near every point there is a common domain for an eventual tail. -/
private theorem varying_jets {ι : Type*} {p : Filter ι} {U : Set ℂ} (ho : IsOpen U)
    {F : ι → ℂ → ℂ} {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G U)
    (hf : ∀ z ∈ U, (∀ᶠ w : ι × ℂ in p ×ˢ 𝓝 z, DifferentiableAt ℂ (F w.1) w.2) ∧
      Tendsto (fun w : ι × ℂ => F w.1 w.2) (p ×ˢ 𝓝 z) (𝓝 (G z))) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k G) p U ∧
    DifferentiableOn ℂ (iteratedDeriv k G) U ∧
    ∀ z ∈ U, ∀ᶠ w : ι × ℂ in p ×ˢ 𝓝 z, DifferentiableAt ℂ (iteratedDeriv k (F w.1)) w.2 := by
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero]
    refine ⟨ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_,hg,fun z hz => (hf z hz).1⟩
    intro z hz
    have hs : Tendsto (fun w : ι × ℂ => G w.2) (p ×ˢ 𝓝 z) (𝓝 (G z)) :=
      (hg.differentiableAt (ho.mem_nhds hz)).continuousAt.tendsto.comp tendsto_snd
    exact (hs.prodMk_nhds (hf z hz).2).mono_right (nhds_le_uniformity _)
  | succ k ih =>
    obtain ⟨hu,hd,hk⟩ := ih
    have hV (z : ℂ) (hz : z ∈ U) :
        ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
          ∀ᶠ n in p, DifferentiableOn ℂ (iteratedDeriv k (F n)) V := by
      obtain ⟨A,hA,W,hW,h⟩ := mem_prod_iff.mp (hk z hz)
      refine ⟨U ∩ interior W,ho.inter isOpen_interior,
        ⟨hz,mem_interior_iff_mem_nhds.mpr hW⟩,inter_subset_left,?_⟩
      filter_upwards [hA] with n hn
      intro x hx
      have h' : DifferentiableAt ℂ (iteratedDeriv k (F n)) x :=
        h (mk_mem_prod hn (interior_subset hx.2))
      exact h'.differentiableWithinAt
    simp only [iteratedDeriv_succ]
    refine ⟨ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_,hd.deriv ho,?_⟩
    · intro z hz
      obtain ⟨V,hVo,hzV,hVU,hfV⟩ := hV z hz
      exact hVo.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
        ((hu.mono hVU).deriv hfV hVo) z hzV
    · intro z hz
      obtain ⟨V,hVo,hzV,_,hfV⟩ := hV z hz
      filter_upwards [tendsto_fst.eventually hfV,
        tendsto_snd.eventually (hVo.eventually_mem hzV)] with w ha hb
      exact (ha.deriv hVo).differentiableAt (hVo.mem_nhds hb)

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

theorem center_jets (i j : α) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n => iteratedDeriv k ((c (b n) j) ∘ σ n ∘ (c (a n) i).symm))
      (iteratedDeriv k ((c t j) ∘ (c t i).symm)) p
      {z | z ∈ (c t i).target ∧ (c t i).symm z ∈ (c t j).source} ∧
    DifferentiableOn ℂ (iteratedDeriv k ((c t j) ∘ (c t i).symm))
      {z | z ∈ (c t i).target ∧ (c t i).symm z ∈ (c t j).source} ∧
    ∀ z ∈ (c t i).target, (c t i).symm z ∈ (c t j).source →
      ∀ᶠ w : ι × ℂ in p ×ˢ 𝓝 z, DifferentiableAt ℂ
        (iteratedDeriv k ((c (b w.1) j) ∘ σ w.1 ∘ (c (a w.1) i).symm)) w.2 := by
  let U := {z | z ∈ (c t i).target ∧ (c t i).symm z ∈ (c t j).source}
  have ho : IsOpen U :=
    (h.hol.2.2.1 i j).preimage (show Continuous (fun z : ℂ => (t,z)) from
      continuous_const.prodMk continuous_id)
  have hd : DifferentiableOn ℂ ((c t j) ∘ (c t i).symm) U := by
    intro z hz
    exact ((Marked.Rechart.self_along (X := fun _ : B => S) h.hol).fixed
      t i j z hz.1 hz.2).differentiableWithinAt
  let F (n : ι) := (c (b n) j) ∘ σ n ∘ (c (a n) i).symm
  have hv (z : ℂ) (hz : z ∈ U) :
      (∀ᶠ w : ι × ℂ in p ×ˢ 𝓝 z, DifferentiableAt ℂ (F w.1) w.2) ∧
      Tendsto (fun w : ι × ℂ => F w.1 w.2) (p ×ˢ 𝓝 z) (𝓝 (c t j ((c t i).symm z))) := by
    have he := h.center_coordinate hg h2 ha hb σ hf hi hm i j _ ((c t i).map_target hz.1) hz.2
    rw [(c t i).right_inv hz.1] at he
    exact ⟨he.1.mono fun _ hw => hw.2.2,he.2⟩
  obtain ⟨hs,hs',hs''⟩ := varying_jets ho hd hv k
  exact ⟨hs,hs',fun z hz hz' => hs'' z ⟨hz,hz'⟩⟩

theorem center_jet_joint (i j : α) (k : ℕ) (x : S)
    (hx : x ∈ (c t i).source) (hy : x ∈ (c t j).source) :
    Tendsto (fun w : ι × ℂ =>
      iteratedDeriv k ((c (b w.1) j) ∘ σ w.1 ∘ (c (a w.1) i).symm) w.2)
      (p ×ˢ 𝓝 (c t i x)) (𝓝 (iteratedDeriv k ((c t j) ∘ (c t i).symm) (c t i x))) := by
  let U := {z | z ∈ (c t i).target ∧ (c t i).symm z ∈ (c t j).source}
  have ho : IsOpen U :=
    (h.hol.2.2.1 i j).preimage (show Continuous (fun z : ℂ => (t,z)) from
      continuous_const.prodMk continuous_id)
  have hz : c t i x ∈ U := ⟨(c t i).map_source hx,by rwa [(c t i).left_inv hx]⟩
  obtain ⟨hu,hd,_⟩ := h.center_jets hg h2 ha hb σ hf hi hm i j k
  exact ((hd.differentiableAt (ho.mem_nhds hz)).continuousAt.tendsto.comp
    tendsto_snd).congr_uniformity (ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hu _ hz)

/-- On each compact subdomain in the central charts, the comparison is
eventually defined and holomorphic and all complex derivatives converge
uniformly to those of the central transition map. -/
theorem center_compact (i j : α) (K : Set ℂ) (hK : IsCompact K)
    (hs : K ⊆ (c t i).target) (hr : MapsTo (c t i).symm K (c t j).source) :
    (∀ᶠ n in p, ∀ z ∈ K, z ∈ (c (a n) i).target ∧
      σ n ((c (a n) i).symm z) ∈ (c (b n) j).source ∧
      DifferentiableAt ℂ ((c (b n) j) ∘ σ n ∘ (c (a n) i).symm) z) ∧
    ∀ k : ℕ, TendstoUniformlyOn
      (fun n => iteratedDeriv k ((c (b n) j) ∘ σ n ∘ (c (a n) i).symm))
      (iteratedDeriv k ((c t j) ∘ (c t i).symm)) p K := by
  constructor
  · have h' : ∀ᶠ w : ι × ℂ in p ×ˢ 𝓝ˢ K,
        w.2 ∈ (c (a w.1) i).target ∧
        σ w.1 ((c (a w.1) i).symm w.2) ∈ (c (b w.1) j).source ∧
        DifferentiableAt ℂ ((c (b w.1) j) ∘ σ w.1 ∘ (c (a w.1) i).symm) w.2 := by
      apply hK.mem_prod_nhdsSet_of_forall
      intro z hz
      have he := h.center_coordinate hg h2 ha hb σ hf hi hm i j _ ((c t i).map_target (hs hz)) (hr hz)
      rw [(c t i).right_inv (hs hz)] at he
      exact he.1
    obtain ⟨A,hA,W,hW,h'⟩ := mem_prod_iff.mp h'
    filter_upwards [hA] with n hn
    intro z hz
    exact h' (mk_mem_prod hn (subset_of_mem_nhdsSet hW hz))
  · intro k
    have ho : IsOpen {z | z ∈ (c t i).target ∧ (c t i).symm z ∈ (c t j).source} :=
      (h.hol.2.2.1 i j).preimage (show Continuous (fun z : ℂ => (t,z)) from
        continuous_const.prodMk continuous_id)
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp
      (h.center_jets hg h2 ha hb σ hf hi hm i j k).1 K (fun _ hz => ⟨hs hz,hr hz⟩) hK

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates
end
