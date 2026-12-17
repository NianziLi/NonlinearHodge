import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonMarkedGerm

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}



variable {s : S} (T : Marking L A s)

namespace Windows

private def region {n : ℕ} (W : Set (Coord n)) (h : IsOpen W) : Parameter where
  dim := n
  region := W
  region_analytic := by
    intro x hx
    exact ⟨W,h,hx,1,fun _ => 0,by fun_prop,fun _ ht => ⟨fun _ => rfl,fun _ => ht⟩⟩

theorem base (u : ↥T.U) :
    ∃ (P : Parameter) (b : P.Pts → ↥T.U), IsOpen P.region ∧
      Topology.IsOpenEmbedding b ∧ BasePlot A P (fun t => (b t).val) ∧ u ∈ range b := by
  let R := Common.base A
  let a := R.c u.val
  let W := a.target ∩ a.symm ⁻¹' T.U
  have hW : IsOpen W := a.symm.isOpen_inter_preimage T.openU
  let b := fun t : W => (⟨a.symm t.val,t.property.2⟩ : ↥T.U)
  let i : ↥W → ↥a.target := fun t => ⟨t.val,t.property.1⟩
  have hi : Topology.IsOpenEmbedding i := Topology.IsOpenEmbedding.of_comp i
    a.open_target.isOpenEmbedding_subtypeVal hW.isOpenEmbedding_subtypeVal
  have hb : Topology.IsOpenEmbedding b := Topology.IsOpenEmbedding.of_comp b
    T.openU.isOpenEmbedding_subtypeVal (a.symm.isOpenEmbedding_restrict.comp hi)
  refine ⟨region W hW,b,hW,hb,?_,?_⟩
  · rw [← Common.plots_eq]
    refine ⟨continuous_subtype_val.comp hb.continuous,?_⟩
    intro t i hi
    have ho := a.symm.isOpen_inter_preimage (R.c i).open_source
    refine ⟨(R.c i) ∘ a.symm,?_,Eventually.of_forall (fun _ => rfl)⟩
    filter_upwards [ho.eventually_mem (show t.val ∈ a.target ∩ a.symm ⁻¹' (R.c i).source from
      ⟨t.property.1,hi⟩)] with z hz
    exact R.change u.val i z hz.1 hz.2
  · have ha : u.val ∈ a.source := R.mem _
    refine ⟨⟨a u.val,a.map_source ha,?_⟩,Subtype.ext (a.left_inv ha)⟩
    rw [Set.mem_preimage,a.left_inv ha]
    exact u.property

theorem point (z : Part L A T.U) :
    ∃ (P : Parameter) (q : P.Pts → Part L A T.U), IsOpen P.region ∧
      Topology.IsOpenEmbedding q ∧
      ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (q t).val.val) ∧
      z ∈ range q := by
  obtain ⟨B,y,hy⟩ := z.val.property
  let V := {w : SmoothPart L (curveCoordinates A) | w.val.1 ∈ T.U}
  have hV : IsOpen V := T.openU.preimage (projection_continuous L (curveCoordinates A))
  let W := chartPoint B ⁻¹' V
  have hW : IsOpen W := hV.preimage (chartPoint_open B).continuous
  let P := paramPart B.D W hW
  let i := pin B.D W hW
  have hP : IsOpen P.region := B.openD.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  have hi : Topology.IsOpenEmbedding i :=
    Topology.IsOpenEmbedding.of_comp _ B.openD.isOpenEmbedding_subtypeVal
      hP.isOpenEmbedding_subtypeVal
  have hv (u : P.Pts) : chartPoint B (i u) ∈ V := by
    obtain ⟨w,hw,he⟩ := u.property
    rw [show i u = w from Subtype.ext he.symm]
    exact hw
  let q : P.Pts → Part L A T.U := fun t => ⟨chartPoint B (i t),hv t⟩
  have hq : Topology.IsOpenEmbedding q := Topology.IsOpenEmbedding.of_comp q
    hV.isOpenEmbedding_subtypeVal ((chartPoint_open B).comp hi)
  have hm : y ∈ W := by
    change (B.c y).1 ∈ T.U
    rw [hy]
    exact z.property
  refine ⟨P,q,hP,hq,?_,⟨y.val,y,hm,rfl⟩,Subtype.ext (Subtype.ext hy)⟩
  have hB : ChartPlot (Classifying L (curveCoordinates A)) B.D B.c :=
    ChartPlot.of_saturated (classifying_stable L _) B.saturated
      (fun t => B.regular (classifying_stable L _) ⟨t,rfl⟩)
  have hi' : ParamHol P B.D i := ⟨hi.continuous,fun _ => ⟨id,
    Eventually.of_forall (fun _ => differentiableAt_id),Eventually.of_forall (fun _ => rfl)⟩⟩
  exact ChartPlot.precomp hB hi'

theorem pair (z : ↥T.U × Part L A T.U) :
    ∃ (P : Parameter) (q : P.Pts → ↥T.U × Part L A T.U),
      Topology.IsOpenEmbedding q ∧ BasePlot A P (fun t => (q t).1.val) ∧
      ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (q t).2.val.val) ∧
      z ∈ range q := by
  obtain ⟨C,c,hC,hc,b,x,hx⟩ := base T z.1
  obtain ⟨B,d,hB,hd,r,y,hy⟩ := point T z.2
  obtain ⟨P,e,a,g,t,hP,ha,hg,hta,htg,he⟩ :=
    pair_domain hC hB isOpen_univ isOpen_univ x y (mem_univ _) (mem_univ _)
  have hp : Topology.IsOpenEmbedding (fun u => (a u,g u)) := by
    apply Topology.IsOpenEmbedding.of_comp _
      (hC.isOpenEmbedding_subtypeVal.prodMap hB.isOpenEmbedding_subtypeVal)
    have eq : Prod.map Subtype.val Subtype.val ∘ (fun u => (a u,g u)) = e ∘ Subtype.val :=
      funext (fun u => (he u).1.symm)
    rw [eq]
    exact e.toHomeomorph.isOpenEmbedding.comp hP.isOpenEmbedding_subtypeVal
  exact ⟨P,fun u => (c (a u),d (g u)),(hc.prodMap hd).comp hp,
    b.precomp ha,r.precomp hg,t,Prod.ext ((congrArg c hta).trans hx)
      ((congrArg d htg).trans hy)⟩
end Windows

/-- For any specified normalized analytic marking, both directions
are continuous in the existing subspace and product topologies. -/
theorem marking_topology :
    ∃ e : Part L A T.U ≃ₜ (↥T.U × FiberSpace L (curveCoordinates A) s),
      e.toEquiv = T.τ := by
  have hc : Continuous T.τ := by
    refine continuous_iff_continuousAt.mpr ?_
    intro z
    obtain ⟨P,q,_,hq,he,t,rfl⟩ := Windows.point T z
    obtain ⟨hb,hr⟩ := T.forward P q he
    have h : Continuous (fun w => (T.τ (q w)).2.val) := chart_continuous hr
    have h' : Continuous (fun w => T.τ (q w)) := (hb.1.subtype_mk (fun w => (T.τ (q w)).1.property)).prodMk
      (h.subtype_mk (fun w => (T.τ (q w)).2.property))
    exact hq.continuousAt_iff.mp h'.continuousAt
  let H := fun z : ↥T.U × Part L A T.U => T.τ.symm (z.1,(T.τ z.2).2)
  have hh : Continuous H := by
    refine continuous_iff_continuousAt.mpr ?_
    intro z
    obtain ⟨P,q,hq,hb,hr,t,rfl⟩ := Windows.pair T z
    have he := T.inverse P (fun w => (q w).1) (fun w => (T.τ (q w).2).2)
      hb (T.forward P (fun w => (q w).2) hr).2
    have h : Continuous (fun w => (H (q w)).val) := chart_continuous he
    exact hq.continuousAt_iff.mp (h.subtype_mk (fun w => (H (q w)).property)).continuousAt
  let i : FiberSpace L (curveCoordinates A) s → Part L A T.U :=
    fun y => ⟨y.val,by rw [y.property];exact T.center⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk (fun y => (i y).property)
  refine ⟨⟨T.τ,hc,?_⟩,rfl⟩
  apply (hh.comp (continuous_fst.prodMk (hi.comp continuous_snd))).congr
  rintro ⟨u,y⟩
  change T.τ.symm (u,(T.τ (i y)).2) = _
  rw [show T.τ (i y) = (⟨s,T.center⟩,y) from T.normal y]
  rfl

theorem marked_homeomorphism (N : MarkedNeighborhood A s) (L : ComplexLieChart e) :
    ∃ e : Part L A N.domain ≃ₜ (↥N.domain × FiberSpace L (curveCoordinates A) s),
      e.toEquiv = (flatProduct N L).τ := marking_topology (flatProduct N L)

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
