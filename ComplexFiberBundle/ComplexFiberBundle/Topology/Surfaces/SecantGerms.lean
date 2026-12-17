import ComplexFiberBundle.Topology.Surfaces.ChartSecantBounds

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ,ℂ) ⊤ S] {F : ℂ → S} {U : Set ℂ}

def HasSecantAngle (L : SecantLaw) (F : ℂ → S) (x : ℂ) (c : ℝ) : Prop :=
  ∀ a : S, F x ∈ (chartAt ℂ a).source →
    ∀ᶠ r in 𝓝[>] (0:ℝ), L.angle (secants (chartAt ℂ a ∘ F) x r) = c

variable {x : ℂ} (L : SecantLaw)
theorem SecantLaw.change_chart (hu : IsOpen U) (hc : ContinuousOn F U)
    (hi : InjOn F U) (hx : x ∈ U) {a b : S}
    (ha : F x ∈ (chartAt ℂ a).source) (hb : F x ∈ (chartAt ℂ b).source) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), L.angle (secants (chartAt ℂ b ∘ F) x r) =
      L.angle (secants (chartAt ℂ a ∘ F) x r) := by
  let e := chartAt ℂ a
  let g := chartAt ℂ b
  obtain ⟨d,W,hd,hw,he⟩ := chart_secants a b ha hb
  have hcx := hc.continuousAt (hu.mem_nhds hx)
  have ht : U ∩ F ⁻¹' (W ∩ (e.source ∩ g.source)) ∈ 𝓝 x :=
    inter_mem (hu.mem_nhds hx) (hcx (inter_mem hw
      (inter_mem (e.open_source.mem_nhds ha) (g.open_source.mem_nhds hb))))
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp ht
  have cf := hc.mono (hs.trans inter_subset_left)
  have ca := e.continuousOn.comp cf (fun _ hy => (hs hy).2.2.1)
  have cb := g.continuousOn.comp cf (fun _ hy => (hs hy).2.2.2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr hr'
  have hp : 0 < r := hr
  have hn (t : I) : nearEnd x r t ∈ ball x R := mem_ball.mpr (by rw [near_dist _ hp];exact hr')
  have hf (t : I) : farEnd x r t ∈ ball x R := mem_ball.mpr (by rw [far_dist _ hp];exact hr')
  have hh (t : I) : F (nearEnd x r t) ≠ F (farEnd x r t) :=
    fun eq => near_far _ hp t (hi (hs (hn t)).1 (hs (hf t)).1 eq)
  exact L.eq (secants_cont ca hn hf)
    (fun t => sub_ne_zero.mpr (fun eq =>
      hh t (e.injOn (hs (hn t)).2.2.1 (hs (hf t)).2.2.1 eq))) (secants_ends _ _ _)
    (secants_cont cb hn hf)
    (fun t => sub_ne_zero.mpr (fun eq =>
      hh t (g.injOn (hs (hn t)).2.2.2 (hs (hf t)).2.2.2 eq))) (secants_ends _ _ _)
    hd (fun t => he _ (hs (hn t)).2.1 _ (hs (hf t)).2.1 (hh t))

theorem SecantLaw.local_angle (hu : IsOpen U) (hc : ContinuousOn F U)
    (hi : InjOn F U) (hx : x ∈ U) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 x, HasSecantAngle L F z c := by
  let a := F x
  let e := chartAt ℂ a
  have hax : F x ∈ e.source := mem_chart_source ℂ _
  have hcx := hc.continuousAt (hu.mem_nhds hx)
  have ht : U ∩ F ⁻¹' e.source ∈ 𝓝 x :=
    inter_mem (hu.mem_nhds hx) (hcx (e.open_source.mem_nhds hax))
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp ht
  have cf := hc.mono (hs.trans inter_subset_left)
  have ca := e.continuousOn.comp cf (fun _ hy => (hs hy).2)
  have ia : InjOn (e ∘ F) (ball x R) :=
    e.injOn.comp (hi.mono (hs.trans inter_subset_left)) (fun _ hy => (hs hy).2)
  obtain ⟨c,hc',he⟩ := L.ball_constant ca ia hR
  refine ⟨c,hc',?_⟩
  filter_upwards [ball_mem_nhds x (half_pos hR)] with z hz
  have hz' := hs (ball_subset_ball (half_lt_self hR).le hz)
  intro b hb
  filter_upwards [L.change_chart hu hc hi hz'.1 (a := a) hz'.2 hb,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hR))] with r hr hr' hr''
  exact hr.trans (he z hz r ⟨hr',hr''⟩)

variable {L}
omit [IsManifold 𝓘(ℂ,ℂ) ⊤ S] in
lemma HasSecantAngle.unique {c d : ℝ} (hc : HasSecantAngle L F x c)
    (hd : HasSecantAngle L F x d) : c = d := by
  have hs := mem_chart_source ℂ (F x)
  obtain ⟨r,hr,hr'⟩ := ((hc _ hs).and (hd _ hs)).exists
  exact hr.symm.trans hr'

theorem SecantLaw.region_angle (L : SecantLaw) (hu : IsOpen U) (hp : IsPreconnected U)
    (hc : ContinuousOn F U) (hi : InjOn F U) (hx : U.Nonempty) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ U, HasSecantAngle L F z c := by
  have := isPreconnected_iff_preconnectedSpace.mp hp
  choose g hg hs using fun x : U => L.local_angle hu hc hi x.property
  have hh (y : U) : HasSecantAngle L F y.val (g y) := (hs y).self_of_nhds
  have hk : IsLocallyConstant g := by
    refine loc_const_of_eventually g (fun x => ?_)
    filter_upwards [continuous_subtype_val.continuousAt (x := x) (hs x)] with y hy
    exact (hh y).unique hy
  obtain ⟨x,hx⟩ := hx
  refine ⟨g ⟨x,hx⟩,hg _,fun z hz => ?_⟩
  rw [hk.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨z,hz⟩]
  exact hh ⟨z,hz⟩

lemma halfVector_reverse (t : I) : halfVector (σ t) = -star (halfVector t) := by
  unfold halfVector
  change Complex.exp ((↑(Real.pi * (1 - t.val)) : ℂ) * Complex.I) =
    -star (Complex.exp (↑(Real.pi * t.val) * Complex.I))
  rw [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [show ((↑(Real.pi * (1 - t.val)) : ℂ) * Complex.I) =
    (Real.pi : ℂ) * Complex.I + (↑(Real.pi * t.val) * -Complex.I) by push_cast;ring,
    Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]

lemma secants_reflect (G : ℂ → ℂ) (x : ℂ) (r : ℝ) :
    secants (G ∘ star) (star x) r = fun t => -secants G x r (σ t) := by
  funext t
  simp only [secants,nearEnd,farEnd,Function.comp_apply,halfVector_reverse,
    star_add,star_sub,star_star,star_mul,show star (r:ℂ) = (r:ℂ) by simp,
    neg_mul,sub_neg_eq_add,← sub_eq_add_neg,neg_sub,mul_comm (r : ℂ)]

omit [IsManifold 𝓘(ℂ,ℂ) ⊤ S] in
theorem HasSecantAngle.reflect {c : ℝ} (hs : HasSecantAngle L F x c)
    (hu : IsOpen U) (hc : ContinuousOn F U) (hi : InjOn F U) (hx : x ∈ U) :
    HasSecantAngle L (F ∘ star) (star x) (-c) := by
  intro a ha
  simp only [Function.comp_apply,star_star] at ha
  let e := chartAt ℂ a
  have hv : U ∩ F ⁻¹' e.source ∈ 𝓝 x :=
    inter_mem (hu.mem_nhds hx) (hc.continuousAt (hu.mem_nhds hx) (e.open_source.mem_nhds ha))
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hv
  have cf := hc.mono (h.trans inter_subset_left)
  have ca := e.continuousOn.comp cf (fun _ hy => (h hy).2)
  filter_upwards [hs a ha,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)]
    with r he hr hr'
  have hp : 0 < r := hr
  have hn (t : I) : nearEnd x r t ∈ ball x R := mem_ball.mpr (by rw [near_dist _ hp];exact hr')
  have hf (t : I) : farEnd x r t ∈ ball x R := mem_ball.mpr (by rw [far_dist _ hp];exact hr')
  have hne (t : I) : secants (e ∘ F) x r t ≠ 0 := sub_ne_zero.mpr (fun h' =>
    near_far _ hp t (hi (h (hn t)).1 (h (hf t)).1 (e.injOn (h (hn t)).2 (h (hf t)).2 h')))
  change L.angle (secants ((e ∘ F) ∘ star) (star x) r) = -c
  rw [secants_reflect,L.flip (secants_cont ca hn hf) hne (secants_ends _ _ _)]
  exact congrArg Neg.neg he

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
