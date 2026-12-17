import ComplexFiberBundle.Geometry.PeriodMaps.PeriodVerticalDifferential

noncomputable section
open Set Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)

section Topological
variable {X : Type*} [TopologicalSpace X] {t : X}
  {g : X → S} {y : X → OrbitSpace V.fiber} {b d : X → Point S k}

/-- An inverse sheet gives a lift over the prescribed base on a neighborhood. -/
theorem continuous_lift_near (hy : ∀ᶠ u in 𝓝 t, ContinuousAt y u)
    (hg : ∀ᶠ u in 𝓝 t, orbitBase V.fiber (y u) = g u) :
    ∃ b : X → Point S k, ∀ᶠ u in 𝓝 t, ContinuousAt b u ∧
      orbitMap V.fiber (b u) = y u ∧ (b u).base = g u := by
  obtain ⟨e,ht,i,he⟩ := V.cover_orbit (y t)
  let c := V.ch i
  refine ⟨fun u => c.coord.symm (e (y u)),?_⟩
  filter_upwards [hy,hg,hy.self_of_nhds.eventually_mem (e.open_source.mem_nhds ht)]
    with u hu hgu hsu
  have hu' : e (y u) ∈ c.coord.target := he.1 (e.map_source hsu)
  have eq : orbitMap V.fiber (c.coord.symm (e (y u))) = y u :=
    (he.2 _ (e.map_source hsu)).symm.trans (e.left_inv hsu)
  have hc : ContinuousAt (fun z => e (y z)) u := (e.continuousAt hsu).comp hu
  exact ⟨(c.coord.symm.continuousAt hu').comp (f := fun z => e (y z)) hc,
    eq,(congrArg (orbitBase V.fiber) eq).trans hgu⟩

theorem continuous_local_lift (t : X) (hy : Continuous y)
    (hg : ∀ u, orbitBase V.fiber (y u) = g u) :
    ∃ b : X → Point S k, ∀ᶠ u in 𝓝 t, ContinuousAt b u ∧
      orbitMap V.fiber (b u) = y u ∧ (b u).base = g u :=
  V.continuous_lift_near (Eventually.of_forall fun _ => hy.continuousAt)
    (Eventually.of_forall hg)

/-- In each bundle frame meeting the first lift, one fixed integer
vector accounts for the entire difference of the two local lifts. -/
def LocalPeriodChange (b d : X → Point S k) (t : X) : Prop :=
  ∀ i, b t ∈ (V.ch i).coord.source → ∃ n : ZVec k, ∀ᶠ u in 𝓝 t,
    b u ∈ (V.ch i).coord.source ∧ d u ∈ (V.ch i).coord.source ∧
      (V.ch i).coord (d u) = (V.ch i).slide n ((V.ch i).coord (b u))

theorem local_agreement_iff (hb : ContinuousAt b t) (hd : ContinuousAt d t) :
    (∀ᶠ u in 𝓝 t, orbitMap V.fiber (b u) = orbitMap V.fiber (d u)) ↔
      V.LocalPeriodChange b d t := by
  constructor
  · intro h i hi
    let c := V.ch i
    have hj : d t ∈ c.coord.source := (c.same_orbit hi h.self_of_nhds).1
    obtain ⟨e,he,hb₀,_,hne⟩ := V.chart_at_lift i (b t) hi
    obtain ⟨f,hf,hd₀,_,hnf⟩ := V.chart_at_lift i (d t) hj
    have he' : e.symm (e (orbitMap V.fiber (b t))) ∈ f.source := by
      rw [e.left_inv hb₀,h.self_of_nhds]
      exact hd₀
    obtain ⟨n,hn⟩ := (c.lift_change c (V.bHol i i) he hf (e.map_source hb₀) he').2.1
    have hq : ContinuousAt (fun u => orbitMap V.fiber (b u)) t :=
      V.orbit_local.continuous.continuousAt.comp hb
    have ht : ContinuousAt (fun u => e (orbitMap V.fiber (b u))) t :=
      (e.continuousAt hb₀).comp (f := fun u => orbitMap V.fiber (b u)) hq
    refine ⟨n,?_⟩
    filter_upwards [h,hb.eventually hne,hd.eventually hnf,ht.eventually hn,
      hb.eventually_mem (c.coord.open_source.mem_nhds hi),
      hd.eventually_mem (c.coord.open_source.mem_nhds hj)] with u eq hu hv hw hbu hdu
    refine ⟨hbu,hdu,?_⟩
    change c.coord (c.coord.symm (f (e.symm (e (orbitMap V.fiber (b u)))))) =
      c.slide n (e (orbitMap V.fiber (b u))) at hw
    rw [e.left_inv hu.1,hu.2,eq,hv.2,c.coord.left_inv hdu] at hw
    exact hw
  · intro h
    obtain ⟨i,hi⟩ := V.cover (b t).base
    obtain ⟨n,hn⟩ := h i (((V.ch i).source_iff (b t)).mpr hi)
    filter_upwards [hn] with u hu
    have he := (V.ch i).orbit_slide n hu.1
    rw [← hu.2.2,(V.ch i).coord.left_inv hu.2.1] at he
    exact he.symm

/-- The slide is a constant integral linear combination in the flat
marking, although its image in the quotient frame varies with the base. -/
theorem local_difference (hb : ContinuousAt b t) (hd : ContinuousAt d t)
    (h : ∀ᶠ u in 𝓝 t, orbitMap V.fiber (b u) = orbitMap V.fiber (d u))
    (i : I) (hi : (b t).base ∈ (V.ch i).base.source) :
    ∃ n : ZVec k, ∀ᶠ u in 𝓝 t,
      (d u).base = (b u).base ∧
      ((V.ch i).coord (d u)).2 - ((V.ch i).coord (b u)).2 =
        ((V.ch i).loc ((V.ch i).base (b u).base)).p (integerIn k n) := by
  obtain ⟨n,hn⟩ := (V.local_agreement_iff hb hd).mp h i
    (((V.ch i).source_iff (b t)).mpr hi)
  refine ⟨n,?_⟩
  filter_upwards [h,hn] with u hu he
  refine ⟨congrArg (orbitBase V.fiber) hu.symm,?_⟩
  rw [he.2.2,(V.ch i).coord_eq (b u) (((V.ch i).source_iff _).mp he.1)]
  exact add_sub_cancel_left _ _


/-- Equality in the quotient is equivalent to equality over the base
and a locally fixed integral difference in every compatible chart. -/
theorem local_difference_iff (hb : ContinuousAt b t) (hd : ContinuousAt d t) :
    (∀ᶠ u in 𝓝 t, orbitMap V.fiber (b u) = orbitMap V.fiber (d u)) ↔
      ∀ i, (b t).base ∈ (V.ch i).base.source → ∃ n : ZVec k, ∀ᶠ u in 𝓝 t,
        (d u).base = (b u).base ∧
        ((V.ch i).coord (d u)).2 - ((V.ch i).coord (b u)).2 =
          ((V.ch i).loc ((V.ch i).base (b u).base)).p (integerIn k n) := by
  refine ⟨fun h => V.local_difference hb hd h,?_⟩
  intro h
  apply (V.local_agreement_iff hb hd).mpr
  intro i hi
  let c := V.ch i
  obtain ⟨n,hn⟩ := h i ((c.source_iff _).mp hi)
  refine ⟨n,?_⟩
  filter_upwards [hn,hb.eventually_mem (c.coord.open_source.mem_nhds hi)] with u hu hbu
  have h₁ := (c.source_iff _).mp hbu
  have h₂ : (d u).base ∈ c.base.source := by rw [hu.1]; exact h₁
  refine ⟨hbu,(c.source_iff _).mpr h₂,Prod.ext ?_ ?_⟩
  · change (c.coord (d u)).1 = (c.coord (b u)).1
    rw [c.coord_eq _ h₁,c.coord_eq _ h₂,hu.1]
  · change (c.coord (d u)).2 =
      (c.coord (b u)).2 + (c.loc (c.coord (b u)).1).p (integerIn k n)
    have he : (c.coord (b u)).1 = c.base (b u).base :=
      congrArg Prod.fst (c.coord_eq _ h₁)
    rw [he,add_comm]
    exact sub_eq_iff_eq_add.mp hu.2

end Topological

section Analytic
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] {t : T}
  {g : T → S} {y : T → OrbitSpace V.fiber} {b d : T → Point S k}

/-- Holomorphicity in all bundle charts meeting the value. -/
def PointHolAt (b : T → Point S k) (t : T) : Prop :=
  ContinuousAt b t ∧ ∀ i, b t ∈ (V.ch i).coord.source →
    DifferentiableAt ℂ (fun u => (V.ch i).coord (b u)) t

/-- Holomorphicity for the atlas of local inverse sheets on the quotient. -/
def OrbitHolAt (y : T → OrbitSpace V.fiber) (t : T) : Prop :=
  ContinuousAt y t ∧ ∀ i (e : OpenPartialHomeomorph (OrbitSpace V.fiber) (E × D k)),
    (V.ch i).IsPeriodChart e → y t ∈ e.source → DifferentiableAt ℂ (fun u => e (y u)) t

/-- Holomorphicity can be tested using any continuous lift near the point. -/
theorem orbit_hol_iff (hc : ContinuousAt b t)
    (he : ∀ᶠ u in 𝓝 t, orbitMap V.fiber (b u) = y u) :
    V.OrbitHolAt y t ↔ V.PointHolAt b t := by
  constructor
  · intro hy
    refine ⟨hc,fun i hi => ?_⟩
    obtain ⟨e,he',h₀,_,hn⟩ := V.chart_at_lift i (b t) hi
    have ht : y t ∈ e.source := by rw [← he.self_of_nhds]; exact h₀
    apply (hy.2 i e he' ht).congr_of_eventuallyEq
    filter_upwards [he,hc.eventually hn] with u hu hv
    rw [← hu,hv.2]
  · intro hb
    have hy : ContinuousAt y t := (V.orbit_local.continuous.continuousAt.comp hc).congr he
    refine ⟨hy,fun j f hf htf => ?_⟩
    obtain ⟨i,hi⟩ := V.cover (b t).base
    have hb₀ := ((V.ch i).source_iff _).mpr hi
    obtain ⟨e,he',h₀,he₀,hn⟩ := V.chart_at_lift i (b t) hb₀
    have hz : e.symm (e (orbitMap V.fiber (b t))) ∈ f.source := by
      rw [e.left_inv h₀,he.self_of_nhds]
      exact htf
    have dh := ((V.ch i).lift_change (V.ch j) (V.bHol i j) he' hf (e.map_source h₀) hz).1
    rw [he₀] at dh
    apply (dh.comp t (hb.2 i hb₀)).congr_of_eventuallyEq
    filter_upwards [he,hc.eventually hn] with u hu hv
    rw [Function.comp_apply,← hv.2,e.left_inv hv.1,hu]

theorem holomorphic_local_lift (hy : ∀ᶠ u in 𝓝 t, V.OrbitHolAt y u)
    (hg : ∀ᶠ u in 𝓝 t, orbitBase V.fiber (y u) = g u) :
    ∃ b : T → Point S k, ∀ᶠ u in 𝓝 t, V.PointHolAt b u ∧
      orbitMap V.fiber (b u) = y u ∧ (b u).base = g u := by
  obtain ⟨b,hb⟩ := V.continuous_lift_near (hy.mono fun _ h => h.1) hg
  have he := hb.mono fun _ h => h.2.1
  refine ⟨b,?_⟩
  filter_upwards [hy,hb,he.eventually_nhds] with u hu hv hw
  exact ⟨(V.orbit_hol_iff hv.1 hw).mp hu,hv.2⟩

theorem holomorphic_lift_iff :
    (∀ᶠ u in 𝓝 t, V.OrbitHolAt y u ∧ orbitBase V.fiber (y u) = g u) ↔
      ∃ b : T → Point S k, ∀ᶠ u in 𝓝 t, V.PointHolAt b u ∧
        orbitMap V.fiber (b u) = y u ∧ (b u).base = g u := by
  constructor
  · intro h
    exact V.holomorphic_local_lift (h.mono fun _ hu => hu.1) (h.mono fun _ hu => hu.2)
  · rintro ⟨b,hb⟩
    have he := hb.mono fun _ h => h.2.1
    filter_upwards [hb,he.eventually_nhds] with u hu hv
    refine ⟨(V.orbit_hol_iff hu.1.1 hv).mpr hu.1,?_⟩
    rw [← hu.2.1,orbitBase_map,hu.2.2]

theorem holomorphic_lifts_agree_iff (hb : V.PointHolAt b t) (hd : V.PointHolAt d t) :
    (∀ᶠ u in 𝓝 t, orbitMap V.fiber (b u) = orbitMap V.fiber (d u)) ↔
      V.LocalPeriodChange b d t :=
  V.local_agreement_iff hb.1 hd.1


/-- The quotient atlas recognizes holomorphic families over the base
precisely by the local holomorphic lifting property. -/
theorem holomorphic_maps_iff :
    (∀ u, V.OrbitHolAt y u ∧ orbitBase V.fiber (y u) = g u) ↔
      ∀ t, ∃ b : T → Point S k, ∀ᶠ u in 𝓝 t, V.PointHolAt b u ∧
        orbitMap V.fiber (b u) = y u ∧ (b u).base = g u := by
  constructor
  · intro h t
    exact V.holomorphic_lift_iff.mp (Eventually.of_forall h)
  · intro h t
    exact (V.holomorphic_lift_iff.mpr (h t)).self_of_nhds

end Analytic
end NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
end
