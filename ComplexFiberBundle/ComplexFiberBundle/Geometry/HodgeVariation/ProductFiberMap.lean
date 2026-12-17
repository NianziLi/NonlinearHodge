import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedGaussManin

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {s t : S}

private theorem chart_complex {C : CurveCoordinates A} {P : Parameter} (hP : IsOpen P.region)
    (B : QuotientChart L C) (x : B.D.Pts) {r : P.Pts → Space L C}
    (hr : ChartPlot (Classifying L C) P r) (t : P.Pts) (ht : B.c x = r t) :
    ∃ g : Coord P.dim → Coord B.D.dim, g t.val = x.val ∧
      AnalyticAt ℂ g t.val ∧
      ∀ᶠ w in 𝓝 t.val, ∃ (p : P.Pts) (a : B.D.Pts),
        p.val = w ∧ a.val = g w ∧ B.c a = r p := by
  have hW := saturated_preimage_open B.open_range hr.saturated
  let W := r ⁻¹' range B.c
  let D := paramPart P W hW
  let u : D.Pts := ⟨t.val,t,⟨x,ht⟩,rfl⟩
  have hD : IsOpen D.region := hP.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  obtain ⟨a,ha,he⟩ := B.inverse_on_plot (classifying_stable L C) hr.saturated
  obtain ⟨g,hg,eh⟩ := ha.2 u
  have h₀ : a u = x := B.inj ((he u).trans ht.symm)
  refine ⟨g,eh.self_of_nhds.trans (congrArg Subtype.val h₀),?_,?_⟩
  · obtain ⟨Z,hZ,ho,hm⟩ := _root_.mem_nhds_iff.mp hg
    have hv := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
      ho (show DifferentiableOn ℂ g Z from fun z hz => (hZ hz).differentiableWithinAt)
    exact hv u.val hm
  · have hh := hD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds eh
    filter_upwards [hh] with w hw
    obtain ⟨z,hz,rfl⟩ := hw
    exact ⟨pin P W hW z,a z,rfl,hz.symm,he z⟩

private theorem read_open_complex {U : Set S} (ho : IsOpen U)
    (H : Part L A U → SmoothPart L (curveCoordinates A))
    (hh : ∀ (P : Parameter) (q : P.Pts → Part L A U),
      ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (q t).val.val) →
        ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (H (q t)).val))
    (B D : QuotientChart L (curveCoordinates A)) (x : B.D.Pts) (y : D.D.Pts)
    (hx : (B.c x).1 ∈ U) (hy : H ⟨chartPoint B x,hx⟩ = chartPoint D y) :
    ∃ F : Coord B.D.dim → Coord D.D.dim, F x.val = y.val ∧
      AnalyticAt ℂ F x.val ∧
      ∀ᶠ z in 𝓝 x.val, ∃ (a : B.D.Pts) (b : D.D.Pts) (ha : (B.c a).1 ∈ U),
        a.val = z ∧ b.val = F z ∧ H ⟨chartPoint B a,ha⟩ = chartPoint D b := by
  have hB : ChartPlot (Classifying L (curveCoordinates A)) B.D B.c :=
    ChartPlot.of_saturated (classifying_stable L _) B.saturated
      (fun t => B.regular (classifying_stable L _) ⟨t,rfl⟩)
  let W := {z : B.D.Pts | (B.c z).1 ∈ U}
  have hW : IsOpen W := ho.preimage (projection_base (q := chartPoint B) hB).1
  let P := paramPart B.D W hW
  let i := pin B.D W hW
  have hP : IsOpen P.region := B.openD.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  have hi : Topology.IsOpenEmbedding i :=
    Topology.IsOpenEmbedding.of_comp _ B.openD.isOpenEmbedding_subtypeVal
      hP.isOpenEmbedding_subtypeVal
  have hv (u : P.Pts) : i u ∈ W := by
    obtain ⟨w,hw,he⟩ := u.property
    rw [show i u = w from Subtype.ext he.symm]
    exact hw
  let q : P.Pts → Part L A U := fun t => ⟨chartPoint B (i t),hv t⟩
  let t : P.Pts := ⟨x.val,x,hx,rfl⟩
  have hi' : ParamHol P B.D i := ⟨hi.continuous,fun _ => ⟨id,
    Eventually.of_forall (fun _ => differentiableAt_id),Eventually.of_forall (fun _ => rfl)⟩⟩
  obtain ⟨F,hF,dF,eF⟩ := chart_complex hP D y (hh P q (hB.precomp hi')) t
    (congrArg Subtype.val hy.symm)
  refine ⟨F,hF,dF,?_⟩
  filter_upwards [eF] with z hz
  obtain ⟨a,b,ha,hb,he⟩ := hz
  exact ⟨i a,b,hv a,ha,hb,Subtype.ext he.symm⟩

/-- A holomorphic map on the fixed fiber has an ambient holomorphic
extension in any pair of de Rham charts. Retract the source chart to
the fiber by a normalized marked product before applying the map. -/
theorem fiber_map (N : MarkedNeighborhood A s)
    (J : FiberSpace L (curveCoordinates A) s ≃ FiberSpace L (curveCoordinates A) t)
    (hj : ∀ (P : Parameter) (q : P.Pts → FiberSpace L (curveCoordinates A) s),
      ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (q z).val.val) →
      ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (J (q z)).val.val))
    (B D : QuotientChart L (curveCoordinates A)) (x : B.D.Pts) (y : D.D.Pts)
    (hx : (B.c x).1 = s) (he : (J ⟨chartPoint B x,hx⟩).val = chartPoint D y) :
    ∃ F : Coord B.D.dim → Coord D.D.dim, F x.val = y.val ∧ AnalyticAt ℂ F x.val ∧
      ∀ᶠ z in 𝓝 x.val, ∀ u : B.D.Pts, u.val = z → ∀ hu : (B.c u).1 = s,
        ∃ v : D.D.Pts, v.val = F z ∧ (J ⟨chartPoint B u,hu⟩).val = chartPoint D v := by
  let T := flatProduct N L
  let f : Part L A N.domain → SmoothPart L (curveCoordinates A) :=
    fun w => (J (T.τ w).2).val
  have hf (P : Parameter) (q : P.Pts → Part L A N.domain)
      (hq : ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (q z).val.val)) :
      ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (f (q z)).val) :=
    hj P _ (T.forward P q hq).2
  have eq (a : B.D.Pts) (ha : (B.c a).1 = s) (hm : (B.c a).1 ∈ N.domain) :
      f ⟨chartPoint B a,hm⟩ = (J ⟨chartPoint B a,ha⟩).val :=
    congrArg (fun w => (J w).val) (congrArg Prod.snd (T.normal ⟨chartPoint B a,ha⟩))
  have hm : (B.c x).1 ∈ N.domain := hx.symm ▸ N.mem
  obtain ⟨F,hF,dF,hg⟩ := read_open_complex N.isOpen f hf B D x y hm ((eq x hx hm).trans he)
  refine ⟨F,hF,dF,?_⟩
  filter_upwards [hg] with z hz
  obtain ⟨a,v,ha,ea,ev,hv⟩ := hz
  intro u eu hu
  have h : a = u := Subtype.ext (ea.trans eu.symm)
  subst a
  exact ⟨v,ev,(eq u hu ha).symm.trans hv⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm
end
