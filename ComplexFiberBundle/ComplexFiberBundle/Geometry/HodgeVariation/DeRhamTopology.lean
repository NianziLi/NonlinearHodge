import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedDeRhamChart

noncomputable section

open Set Filter Metric
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {f : X → S} {A : SmoothProjectiveCurves f}
  {L : ComplexLieChart e} {C : CurveCoordinates A}


/-- Quotient topology from actual differential classifying families. -/
scoped instance quotientTopology (L : ComplexLieChart e) (C : CurveCoordinates A) :
    TopologicalSpace (Space L C) where
  IsOpen := PlotOpen (Classifying L C)
  isOpen_univ := fun _ _ _ => isOpen_univ
  isOpen_inter V W hv hw := fun P q hq => (hv P q hq).inter (hw P q hq)
  isOpen_sUnion V hV := by
    intro P q hq
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun W hW => hV W hW P q hq

theorem chart_continuous {P : Parameter} {q : P.Pts → SmoothPart L C}
    (h : ChartPlot (Classifying L C) P (fun t => (q t).val)) : Continuous q := by
  have hc : Continuous (fun t => (q t).val) := by
    refine ⟨fun V hV => ?_⟩
    exact saturated_preimage_open hV h.saturated
  exact hc.subtype_mk (fun t => (q t).property)

theorem projection_base {P : Parameter} {q : P.Pts → SmoothPart L C}
    (h : ChartPlot (Classifying L C) P (fun t => (q t).val)) :
    BasePlot A P (fun t => (q t).val.1) :=
  (comparison_hol L C P _ h.saturated).1

theorem projection_continuous (L : ComplexLieChart e) (C : CurveCoordinates A) :
    Continuous (fun z : SmoothPart L C => z.val.1) := by
  have hc : Continuous (fun z : Space L C => z.1) := by
    refine ⟨fun V hV => ?_⟩
    intro P q hq
    obtain ⟨hb,_⟩ := hq
    exact hV.preimage hb.1
  exact hc.comp continuous_subtype_val

theorem smooth_open (L : ComplexLieChart e) (C : CurveCoordinates A) :
    IsOpen {z : Space L C | Smooth L C z} := by
  intro P q hq
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨B,hx⟩
  filter_upwards [(B.open_range P q hq).mem_nhds
    (show x ∈ q ⁻¹' range B.c from hx)] with t ht
  exact ⟨B,ht⟩

private def coordMap (B : GeometricChart (Classifying L C)) (z : B.D.Pts) :
    SmoothPart L C := ⟨B.c z,B,z,rfl⟩

private theorem coordPlot (B : GeometricChart (Classifying L C)) :
    ChartPlot (Classifying L C) B.D B.c :=
  ChartPlot.of_saturated (classifying_stable L C) B.saturated
    (fun z => B.regular (classifying_stable L C) ⟨z,rfl⟩)

private theorem coordOpen (B : GeometricChart (Classifying L C)) :
    Topology.IsOpenEmbedding (coordMap B) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact chart_continuous (coordPlot B)
  · intro a b h
    exact B.inj (congrArg Subtype.val h)
  · intro V hV
    have ho : IsOpen (B.c '' V) := (B.open_iff V).mpr hV
    have he : coordMap B '' V = Subtype.val ⁻¹' (B.c '' V) := by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,ht,rfl⟩
      · rintro ⟨t,ht,he⟩
        exact ⟨t,ht,Subtype.ext he⟩
    rw [he]
    exact ho.preimage continuous_subtype_val

private def openParam {n : ℕ} (V : Set (Coord n)) (hV : IsOpen V) : Parameter where
  dim := n
  region := V
  region_analytic := by
    intro x hx
    exact ⟨V,hV,hx,1,fun _ => 0,by fun_prop,fun _ h => ⟨fun _ => rfl,fun _ => h⟩⟩

private def Enough {Y : Type*} [TopologicalSpace Y] (p : Plots Y) : Prop :=
  ∀ y : Y, ∃ (D : Parameter) (q : D.Pts → Y), IsOpen D.region ∧
    Topology.IsOpenEmbedding q ∧ p D q ∧ y ∈ range q

private theorem enough_chart (L : ComplexLieChart e) (C : CurveCoordinates A) :
    Enough (inducedPlots (ChartPlot (Classifying L C))
      (fun z : SmoothPart L C => z.val)) := by
  intro y
  obtain ⟨B,t,ht⟩ := y.property
  exact ⟨B.D,coordMap B,B.openD,coordOpen B,coordPlot B,t,Subtype.ext ht⟩

private theorem enough_base (A : SmoothProjectiveCurves f) : Enough (BasePlot A) := by
  intro s
  let a := (A.localChart s).e
  let E := EuclideanSpace.equiv (Fin (A.baseDimension s)) ℂ
  let W := E.symm ⁻¹' a.target
  have hw : IsOpen W := a.open_target.preimage E.symm.continuous
  let D := openParam W hw
  let j : D.Pts → ↥a.target := fun t => ⟨E.symm t.val,t.property⟩
  have hj : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.of_comp j a.open_target.isOpenEmbedding_subtypeVal
      (E.symm.toHomeomorph.isOpenEmbedding.comp hw.isOpenEmbedding_subtypeVal)
  let q := fun x : D.Pts => a.symm (E.symm x.val)
  have hq : Topology.IsOpenEmbedding q := a.symm.isOpenEmbedding_restrict.comp hj
  have hm : E (a s) ∈ W := by
    simp only [W,Set.mem_preimage,ContinuousLinearEquiv.symm_apply_apply]
    exact a.map_source (A.localChart s).mem
  refine ⟨D,q,hw,hq,⟨hq.continuous,?_⟩,⟨E (a s),hm⟩,?_⟩
  · intro x u hx
    let b := (A.localChart u).e
    let V := {z | z ∈ a.target ∧ a.symm z ∈ b.source}
    have hv : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      filter_upwards [a.open_target.mem_nhds hz.1,
        (a.symm.continuousAt hz.1).eventually (b.open_source.eventually_mem hz.2)]
        with w hw hw'
      exact ⟨hw,hw'⟩
    refine ⟨fun z => b (a.symm (E.symm z)),?_,Eventually.of_forall fun _ => rfl⟩
    have hm' : E.symm x.val ∈ V := ⟨x.property,hx⟩
    filter_upwards [E.symm.continuous.continuousAt.eventually (hv.eventually_mem hm')]
      with z hz
    exact (((A.compatible s u).1 _ hz).differentiableAt (hv.mem_nhds hz)).comp z
      (E.symm.differentiable z)
  · change a.symm (E.symm (E (a s))) = s
    rw [E.symm_apply_apply,a.left_inv (A.localChart s).mem]

private theorem enough_restrict {Y : Type*} [TopologicalSpace Y]
    {p : Plots Y} (hp : Enough p) (hs : ParamStable p)
    {U : Set Y} (hU : IsOpen U) : Enough (inducedPlots p (fun z : U => z.val)) := by
  intro y
  obtain ⟨D,c,hD,hc,hm,x,hx⟩ := hp y.val
  let V := c ⁻¹' U
  have hV : IsOpen V := hU.preimage hc.continuous
  let W := Subtype.val '' V
  have hW : IsOpen W := hD.isOpenEmbedding_subtypeVal.isOpenMap V hV
  let P := openParam W hW
  let j : P.Pts → D.Pts := pin D V hV
  have hj : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.of_comp j hD.isOpenEmbedding_subtypeVal
      hW.isOpenEmbedding_subtypeVal
  have he : ParamHol P D j := by
    refine ⟨hj.continuous,fun t => ⟨fun z => z,?_,?_⟩⟩
    · exact Eventually.of_forall fun _ => differentiableAt_id
    · exact Eventually.of_forall fun _ => rfl
  have hu : ∀ t, c (j t) ∈ U := by
    intro t
    obtain ⟨z,hz,he⟩ := t.property
    have he' : z = j t := Subtype.ext he
    rw [← he']
    exact hz
  let q : P.Pts → U := fun t => ⟨c (j t),hu t⟩
  have hq : Topology.IsOpenEmbedding q :=
    Topology.IsOpenEmbedding.of_comp q hU.isOpenEmbedding_subtypeVal (hc.comp hj)
  have hx' : x ∈ V := by
    change c x ∈ U
    rw [hx]
    exact y.property
  refine ⟨P,q,hW,hq,hs D P c j hm he,⟨x.val,x,hx',rfl⟩,?_⟩
  exact Subtype.ext hx

private theorem enough_product {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Plots Y} {q : Plots Z} (hp : Enough p) (hq : Enough q)
    (sp : ParamStable p) (sq : ParamStable q) :
    Enough (fun P r => p P (fun t => (r t).1) ∧ q P (fun t => (r t).2) : Plots (Y × Z)) := by
  rintro ⟨x,y⟩
  obtain ⟨D,c,hD,hc,hm,i,rfl⟩ := hp x
  obtain ⟨E,a,hE,ha,hn,j,rfl⟩ := hq y
  let e : Coord (D.dim+E.dim) ≃L[ℂ] Coord D.dim × Coord E.dim :=
    ContinuousLinearEquiv.ofFinrankEq (by simp only [Coord,Module.finrank_prod,
      Module.finrank_pi,Fintype.card_fin])
  let W := e ⁻¹' (D.region ×ˢ E.region)
  have hW : IsOpen W := (hD.prod hE).preimage e.continuous
  let P := openParam W hW
  let α : P.Pts → D.Pts := fun t => ⟨(e t.val).1,t.property.1⟩
  let β : P.Pts → E.Pts := fun t => ⟨(e t.val).2,t.property.2⟩
  have hα : ParamHol P D α :=
    ⟨(e.continuous.comp continuous_subtype_val).fst.subtype_mk (fun t => t.property.1),
      fun t => ⟨fun z => (e z).1,Eventually.of_forall (fun z => (e.differentiable z).fst),
        Eventually.of_forall (fun _ => rfl)⟩⟩
  have hβ : ParamHol P E β :=
    ⟨(e.continuous.comp continuous_subtype_val).snd.subtype_mk (fun t => t.property.2),
      fun t => ⟨fun z => (e z).2,Eventually.of_forall (fun z => (e.differentiable z).snd),
        Eventually.of_forall (fun _ => rfl)⟩⟩
  have he : Topology.IsOpenEmbedding (fun t => (α t,β t)) :=
    Topology.IsOpenEmbedding.of_comp _
      (hD.isOpenEmbedding_subtypeVal.prodMap hE.isOpenEmbedding_subtypeVal)
      (e.toHomeomorph.isOpenEmbedding.comp hW.isOpenEmbedding_subtypeVal)
  have hj : e.symm (i.val,j.val) ∈ W := by
    rw [show W = _ from rfl,Set.mem_preimage,e.apply_symm_apply]
    exact ⟨i.property,j.property⟩
  let t : P.Pts := ⟨_,hj⟩
  refine ⟨P,fun t => (c (α t),a (β t)),hW,(hc.prodMap ha).comp he,
    ⟨sp D P c α hm hα,sq E P a β hn hβ⟩,t,?_⟩
  have he' : e t.val = (i.val,j.val) := e.apply_symm_apply _
  exact Prod.ext (congrArg c (Subtype.ext (congrArg Prod.fst he')))
    (congrArg a (Subtype.ext (congrArg Prod.snd he')))

private theorem continuous_of_enough {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Plots Y} (hp : Enough p) (F : Y → Z)
    (h : ∀ P q, p P q → Continuous (fun t => F (q t))) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨D,q,_,hq,hm,t,rfl⟩ := hp y
  exact hq.continuousAt_iff.mp (h D q hm).continuousAt

/-- The product chart, with both sides carrying their ordinary
topologies. Continuity of the inverse follows by extending it to the
open product with the entire local part via the already constructed
fiber coordinate. This avoids any smoothness assumption on the fiber. -/
theorem normalizedDeRhamHomeomorph (f : X → S) (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    [T2Space G] [ConnectedSpace G] (L : ComplexLieChart e) (hsemi : SemisimpleGroup G)
    (s : S) :
    let C := curveCoordinates A
    let R := SmoothPart L C
    let π : R → S := fun z => z.val.1
    let Rₛ := {y : R // π y = s}
    let part := fun U : Set S => {z : R // π z ∈ U}
    ∃ U : Set S, IsOpen U ∧ ∃ hs : s ∈ U,
      ∃ B : part U ≃ₜ (↥U × Rₛ), (∀ z : part U, (B z).1.val = π z.val) ∧
        ∀ y : Rₛ, B ⟨y.val,by rw [y.property]; exact hs⟩ = (⟨s,hs⟩,y) := by
  intro C R π Rₛ part
  obtain ⟨U,hU,hs,B,⟨hf,hg⟩,hπ,hfix⟩ := normalizedDeRhamChart f A genus L hsemi s
  let p : Plots R := inducedPlots (ChartPlot (Classifying L C)) Subtype.val
  have sp : ParamStable p := fun _ _ _ _ h hk => ChartPlot.precomp h hk
  have sb : ParamStable (BasePlot A) := fun _ _ _ _ h hk => h.precomp hk
  have ho : IsOpen (π ⁻¹' U) := hU.preimage (projection_continuous L C)
  let q : Plots (part U) := inducedPlots p Subtype.val
  let b : Plots ↥U := inducedPlots (BasePlot A) Subtype.val
  have sq : ParamStable q := fun P Q z k hz hk => sp P Q _ k hz hk
  have sb' : ParamStable b := fun P Q z k hz hk => sb P Q _ k hz hk
  have hq : Enough q := enough_restrict (enough_chart L C) sp ho
  have hb : Enough b := enough_restrict (enough_base A) sb hU
  have hc : Continuous B := by
    apply continuous_of_enough hq
    intro P a ha
    obtain ⟨ha₁,ha₂⟩ := hf P a ha
    have he : Continuous (fun t => (B (a t)).2.val) := chart_continuous ha₂
    exact (ha₁.1.subtype_mk (fun t => (B (a t)).1.property)).prodMk
      (he.subtype_mk (fun t => (B (a t)).2.property))
  let F := fun z : ↥U × part U => B.symm (z.1,(B z.2).2)
  have hF : Continuous F := by
    apply continuous_of_enough (enough_product hb hq sb' sq)
    intro P a ha
    have he := hg P (fun t => (a t).1) (fun t => (B (a t).2).2)
      ha.1 (hf P (fun t => (a t).2) ha.2).2
    have he' : Continuous (fun t => (F (a t)).val) := chart_continuous he
    exact he'.subtype_mk (fun t => (F (a t)).property)
  let i : Rₛ → part U := fun y => ⟨y.val,by rw [y.property]; exact hs⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk (fun y => (i y).property)
  have hc' : Continuous B.symm := by
    apply (hF.comp (continuous_fst.prodMk (hi.comp continuous_snd))).congr
    rintro ⟨u,y⟩
    change B.symm (u,(B (i y)).2) = _
    rw [show B (i y) = (⟨s,hs⟩,y) from hfix y]
  exact ⟨U,hU,hs,⟨B,hc,hc'⟩,hπ,hfix⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
