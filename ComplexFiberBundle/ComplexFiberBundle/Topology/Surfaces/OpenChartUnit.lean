import ComplexFiberBundle.Topology.Surfaces.CenteredPairs

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


lemma inverse_unit {f H : ℂ → ℂ} {x : ℂ} {V W : Set ℂ} (hv : V ∈ 𝓝 x)
    (hw : W ∈ 𝓝 (f x)) (hc : ContinuousOn f V) (hd : ContinuousOn H W) (hi : InjOn H W)
    (he : ∀ z ∈ V, H (f z) = z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), increment (secants f x r) = Real.pi ∨
      increment (secants f x r) = -Real.pi := by
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp hw
  have hW : closedBall (f x) (R/2) ⊆ W := (closedBall_subset_ball (half_lt_self hR)).trans hs
  obtain ⟨ρ,hρ,hs'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hv (hc.continuousAt hv (closedBall_mem_nhds (f x) (half_pos hR))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)]
    with r h₀ h₁
  have hr : 0 < r := h₀
  have hn (t : I) : nearEnd x r t ∈ ball x ρ := mem_ball.mpr (by rw [near_dist _ hr]; exact h₁)
  have hf (t : I) : farEnd x r t ∈ ball x ρ := mem_ball.mpr (by rw [far_dist _ hr]; exact h₁)
  have cn : Continuous (nearEnd x r) := continuous_const.add
    (continuous_const.mul halfVector_continuous)
  have cf : Continuous (farEnd x r) := continuous_const.sub
    (continuous_const.mul halfVector_continuous)
  refine secant_pair_unit (x:=x) hr hR
    (hc.comp_continuous cn (fun t => (hs' (hn t)).1))
    (hc.comp_continuous cf (fun t => (hs' (hf t)).1))
    (fun t => (hs' (hn t)).2) (fun t => (hs' (hf t)).2)
    ?_ ?_ (hd.mono hW) (hi.mono hW)
    (fun t => he _ (hs' (hn t)).1) (fun t => he _ (hs' (hf t)).1)
  · simp [nearEnd,farEnd,halfVector_start,halfVector_end,sub_eq_add_neg]
  · simp [nearEnd,farEnd,halfVector_start,halfVector_end,sub_eq_add_neg]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {U : Set ℂ} {F : ℂ → S}

/-- The small positive half-circles in an open chart have secant angle
precisely π or −π. Injectivity without a local inverse is not used here. -/
lemma HasSecantAngle.unit {x : ℂ} {c : ℝ} (h : HasSecantAngle logSecants F x c)
    (hu : IsOpen U) (hx : x ∈ U)
    (ho : Topology.IsOpenEmbedding (fun z : U => F z.val)) :
    c = Real.pi ∨ c = -Real.pi := by
  let a := F x
  let g := chartAt ℂ a
  have ha : F x ∈ g.source := mem_chart_source ℂ _
  let f := fun z : U => F z.val
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  have : Nonempty S := ⟨F x⟩
  let e := ho.toOpenPartialHomeomorph f
  have he : e.source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have hc : ContinuousOn F U := continuousOn_iff_continuous_domRestrict.mpr ho.continuous
  let V := U ∩ F ⁻¹' g.source
  let W := g.target ∩ g.symm ⁻¹' e.target
  let H := Subtype.val ∘ e.symm ∘ g.symm
  have hv : V ∈ 𝓝 x := inter_mem (hu.mem_nhds hx)
    (hc.continuousAt (hu.mem_nhds hx) (g.open_source.mem_nhds ha))
  have hb : F x ∈ e.target :=
    e.map_source (show (⟨x,hx⟩ : U) ∈ e.source by rw [he]; exact mem_univ _)
  have hw : W ∈ 𝓝 (g (F x)) := inter_mem (g.open_target.mem_nhds (g.map_source ha))
    (g.symm.continuousAt (g.map_source ha)
      (e.open_target.mem_nhds (by rw [g.left_inv ha]; exact hb)))
  have hF : ContinuousOn (g ∘ F) V :=
    g.continuousOn.comp (hc.mono inter_subset_left) (fun _ h => h.2)
  have hH : ContinuousOn H W := continuous_subtype_val.comp_continuousOn
    (e.symm.continuousOn.comp (g.symm.continuousOn.mono inter_subset_left)
      (fun _ h => h.2))
  have hi : InjOn H W := fun _ ha _ hb h =>
    g.symm.injOn ha.1 hb.1 (e.symm.injOn ha.2 hb.2 (Subtype.ext h))
  have hf (z) (hz : z ∈ V) : H (g (F z)) = z := by
    simp only [H,Function.comp_apply,g.left_inv hz.2]
    exact congrArg Subtype.val (e.left_inv
      (show (⟨z,hz.1⟩ : U) ∈ e.source by rw [he]; exact mem_univ _))
  obtain ⟨r,hr,hr'⟩ := ((h a ha).and (inverse_unit hv hw hF hH hi hf)).exists
  rw [← hr]
  exact hr'

theorem openChartUnit [IsManifold 𝓘(ℂ,ℂ) ⊤ S] (hu : IsOpen U)
    (hp : IsPreconnected U) (hne : U.Nonempty)
    (ho : Topology.IsOpenEmbedding (fun z : U => F z.val)) :
    (∀ z ∈ U, HasSecantAngle logSecants F z Real.pi) ∨
    (∀ z ∈ U, HasSecantAngle logSecants F z (-Real.pi)) := by
  have hc := continuousOn_iff_continuous_domRestrict.mpr (show Continuous (U.domRestrict F) from ho.continuous)
  have hi : InjOn F U := fun x hx y hy h =>
    congrArg Subtype.val (show (⟨x,hx⟩ : U) = ⟨y,hy⟩ from ho.injective h)
  obtain ⟨c,_,h⟩ := logSecants.region_angle hu hp hc hi hne
  obtain ⟨x,hx⟩ := hne
  rcases (h x hx).unit hu hx ho with rfl|rfl
  · exact Or.inl h
  · exact Or.inr h

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
