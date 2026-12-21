import NonlinearBKNMorphism.Examples.Subfibrations.EulerDisks
import NonlinearBKNMorphism.Examples.Subfibrations.EulerNormal
import NonlinearBKNMorphism.Examples.Subfibrations.SurfaceEuler

/-! Small coordinate disks have admissible inverse sheets even at branch points. -/

noncomputable section
open Set Filter Topology Metric
open scoped Manifold

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] {π : M → S}

private theorem power_chart (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (ho : IsOpenMap π)
    (x : M) : ∃ (n : ℕ) (e : OpenPartialHomeomorph M ℂ), 0 < n ∧ x ∈ e.source ∧ e x = 0 ∧
      (∀ y : M, x ∈ (chartAt ℂ y).source →
        AnalyticAt ℂ (chartAt ℂ y ∘ e.symm) 0 ∧
        AnalyticAt ℂ (e ∘ (chartAt ℂ y).symm) (chartAt ℂ y x)) ∧
      ∀ᶠ y in 𝓝 x, chartAt ℂ (π x) (π y) - chartAt ℂ (π x) (π x) = e y ^ n := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (π x)
  let f : ℂ → ℂ := b ∘ π ∘ a.symm
  have ha : x ∈ a.source := mem_chart_source _ _
  have hb : π x ∈ b.source := mem_chart_source _ _
  have hf : AnalyticAt ℂ f (a x) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hnear : ∀ᶠ y in 𝓝 x, π y ∈ b.source :=
      hπ.continuous.continuousAt (b.open_source.mem_nhds hb)
    filter_upwards [a.open_target.mem_nhds (a.map_source ha),
      (a.tendsto_symm ha).eventually hnear] with z hz hw
    have ha' : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) a.symm z :=
      (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) x).mdifferentiableAt_symm hz
    have hb' : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) b (π (a.symm z)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) (π x)).mdifferentiableAt hw
    exact ((hb'.comp _ (hπ _)).comp z ha').differentiableAt
  have hn : ¬ ∀ᶠ z in 𝓝 (a x), f z - b (π x) = 0 := by
    intro he
    have hh : {z | f z - b (π x) = 0} ∈ 𝓝 (a x) := he
    have h₀ := a.symm.image_mem_nhds (a.map_source ha) hh
    rw [a.left_inv ha] at h₀
    have he' := b.image_mem_nhds hb (ho.image_mem_nhds h₀)
    obtain ⟨z,hz,hz'⟩ := ((show ∀ᶠ z in 𝓝[≠] (b (π x)), z ≠ b (π x) from
      self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds he')).exists
    obtain ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩ := hz'
    exact hz (sub_eq_zero.mp (show f w - b (π x) = 0 from hw))
  obtain ⟨n,u,hpos,hu,hzero,hu₁,hu₂,he⟩ := normal_form (hf.sub analyticAt_const)
    (by simp [f,a.left_inv ha]) hn
  let e := a.trans u
  refine ⟨n,e,hpos,⟨ha,hu⟩,hzero,?_,?_⟩
  · intro y hy
    have inv : u.symm 0 = a x := by rw [← hzero,u.left_inv hu]
    have h₁ := change_analytic x y (a.map_source ha) (by rwa [a.left_inv ha])
    have h₂ := change_analytic y x ((chartAt ℂ y).map_source hy)
      (by rwa [(chartAt ℂ y).left_inv hy])
    have he₁ : AnalyticAt ℂ (chartAt ℂ y ∘ a.symm) (u.symm 0) := inv.symm ▸ h₁
    have he₂ : AnalyticAt ℂ u ((a ∘ (chartAt ℂ y).symm) (chartAt ℂ y x)) := by
      rwa [Function.comp_apply,(chartAt ℂ y).left_inv hy]
    exact ⟨he₁.comp hu₂,he₂.comp h₂⟩
  · filter_upwards [a.open_source.mem_nhds ha, (a.continuousAt ha).tendsto.eventually he]
      with y hy he'
    change b (π (a.symm (a y))) - b (π x) = _ at he'
    rw [a.left_inv hy] at he'
    exact he'

private theorem shrink_power {n : ℕ} (hn : 0 < n) {P : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ t : ℝ, 0 < t ∧ t ^ n = r ∧ P t := by
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pow_pos hε n))] with r hr hr'
  have hr₀ : 0 < r := hr
  let t := r ^ ((n : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hr₀ _
  have he : t ^ n = r := Real.rpow_inv_natCast_pow hr₀.le hn.ne'
  have hl : t < ε := lt_of_pow_lt_pow_left₀ n hε.le (he.trans_lt hr')
  exact ⟨t,ht,he,hh (by simpa [mem_ball,Real.dist_eq,abs_of_pos ht] using hl) ht⟩

variable [T2Space M]

/-- The neighborhood may be constrained in advance, for instance to
separate the branches or to lie inside an injectivity neighborhood. -/
theorem good_sheet (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (ho : IsOpenMap π)
    {A : CoreAtlas M} (hA : A.Preferred) {x : M} {W : Set M} (hw : W ∈ 𝓝 x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), A.Good (V ∩ π ⁻¹' coordDisk (π x) r) := by
  obtain ⟨n,e,hn,he,he₀,heA,hf⟩ := power_chart hπ ho x
  let b := chartAt ℂ (π x)
  have hb : π x ∈ b.source := mem_chart_source _ _
  have hpt : 0 ∈ e.target := he₀ ▸ e.map_source he
  have hinv : e.symm 0 = x := by rw [← he₀,e.left_inv he]
  have hu := CoreAtlas.good_disks hA e.symm hpt (by
    intro y
    rw [hinv]
    exact heA y)
  have hk : ∀ᶠ y in 𝓝 x, y ∈ W ∧ y ∈ e.source ∧ π y ∈ b.source ∧
      b (π y) - b (π x) = e y ^ n :=
    Eventually.and hw ((e.open_source.eventually_mem he).and
      ((hπ.continuous.continuousAt.tendsto.eventually (b.open_source.eventually_mem hb)).and hf))
  obtain ⟨V,hV,hop,hx⟩ := mem_nhds_iff.mp hk
  refine ⟨V,hop,hx,fun y hy => (hV hy).1,?_⟩
  have hd := disks_in (e.symm.continuousAt hpt |>.preimage_mem_nhds
    (show V ∈ 𝓝 (e.symm 0) by rw [hinv]; exact hop.mem_nhds hx))
  have hgood := shrink_power hn (hu.and (hd.and (disks_in (e.open_target.mem_nhds hpt))))
  filter_upwards [hgood,disks_in (b.open_target.mem_nhds (b.map_source hb))] with r ht hr
  obtain ⟨t,ht,rfl,hg,htv,hte⟩ := ht
  have hiff (y : M) (hy : y ∈ V) : π y ∈ coordDisk (π x) (t ^ n) ↔ e y ∈ ball 0 t := by
    change π y ∈ b.symm '' ball _ _ ↔ _
    rw [b.symm_image_eq_source_inter_preimage hr, mem_inter_iff, mem_preimage,
      and_iff_right (hV hy).2.2.1, mem_ball, dist_eq_norm, (hV hy).2.2.2,
      norm_pow, mem_ball, dist_zero_right]
    exact pow_lt_pow_iff_left₀ (norm_nonneg _) ht.le hn.ne'
  have heq : V ∩ π ⁻¹' coordDisk (π x) (t ^ n) = e.symm '' ball 0 t := by
    ext y
    constructor
    · rintro ⟨hy,h⟩
      exact ⟨e y,(hiff y hy).mp h,e.left_inv (hV hy).2.1⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨htv hz,(hiff _ (htv hz)).mpr (by rwa [e.right_inv (hte hz)])⟩
  rwa [heq]

end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
