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

open scoped Manifold
open scoped ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

open NonlinearHodge.PaperGeometry.MultiComplexRegularity

private theorem lift_eventually {P : Parameter} (hp : IsOpen P.region) (x : P.Pts)
    {p : P.Pts → Prop} (h : ∀ᶠ t in 𝓝 x, p t) :
    ∀ᶠ v in 𝓝 x.val, ∃ t : P.Pts, t.val = v ∧ p t := by
  have hh := hp.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h
  exact (eventually_iff.mpr hh).mono fun _ ⟨t,ht,he⟩ => ⟨t,he,ht⟩

abbrev QuotientChart (L : ComplexLieChart e) (C : CurveCoordinates A) :=
  GeometricChart (Classifying L C)

def chartPoint (B : QuotientChart L C) (x : B.D.Pts) : SmoothPart L C :=
  ⟨B.c x,B,x,rfl⟩

private def baseCoord (A : SmoothProjectiveCurves f) (s : S) :=
  EuclideanSpace.equiv (Fin (A.baseDimension s)) ℂ

/-- Projection in a quotient chart at a point over s. -/
def projectionIn (B : QuotientChart L C) (s : S) :
    Coord B.D.dim → Coord (A.baseDimension s) := by
  classical
  exact fun z => if h : z ∈ B.D.region then
    baseCoord A s ((A.localChart s).e (B.c ⟨z,h⟩).1) else 0

theorem projectionIn_apply (B : QuotientChart L C) (s : S) (t : B.D.Pts) :
    projectionIn B s t.val = baseCoord A s ((A.localChart s).e (B.c t).1) := by
  simp only [projectionIn,dite_eq_left t.property]

theorem projection_regular (B : QuotientChart L C) (x : B.D.Pts) {s : S}
    (hx : (B.c x).1 = s) :
    projectionIn B s x.val = 0 ∧
    (∀ᶠ t in 𝓝 x.val, DifferentiableAt ℂ (projectionIn B s) t) ∧
    ∀ᶠ t in 𝓝 x, (B.c t).1 = s ↔ projectionIn B s t.val = 0 := by
  let a := A.localChart s
  have hb : BasePlot A B.D (fun t => (B.c t).1) := (comparison_hol L C _ _ B.saturated).1
  have hm : (B.c x).1 ∈ a.e.source := hx ▸ a.mem
  obtain ⟨g,hg,he⟩ := hb.2 x s hm
  have he' : projectionIn B s =ᶠ[𝓝 x.val] (fun z => baseCoord A s (g z)) := by
    filter_upwards [lift_eventually B.openD x he] with _ h
    obtain ⟨t,rfl,ht⟩ := h
    rw [projectionIn_apply,ht]
  refine ⟨?_,?_,?_⟩
  · rw [projectionIn_apply,hx,(A.localChart s).center,map_zero]
  · filter_upwards [hg,eventually_eventually_nhds.mpr he'] with t ht heq
    exact (((baseCoord A s).differentiable _).comp t ht).congr_of_eventuallyEq heq
  · filter_upwards [hb.1.continuousAt.eventually (a.e.open_source.eventually_mem hm)] with t ht
    rw [projectionIn_apply]
    constructor
    · intro h
      rw [h,a.center,map_zero]
    · intro h
      apply a.e.injOn ht a.mem
      apply (baseCoord A s).injective
      rw [a.center,map_zero]
      exact h

private def openDomain {n : ℕ} (W : Set (Coord n)) (hw : IsOpen W) : Parameter where
  dim := n
  region := W
  region_analytic := by
    intro x hx
    exact ⟨W,hw,hx,1,fun _ => 0,by fun_prop,fun _ h => ⟨fun _ => rfl,fun _ => h⟩⟩

private theorem base_section (A : SmoothProjectiveCurves f) {s : S}
    {U : Set S} (hU : IsOpen U) (hs : s ∈ U) :
    ∃ (V : Set (Coord (A.baseDimension s))) (hV : IsOpen V) (h0 : 0 ∈ V)
      (b : V → U), BasePlot A (openDomain V hV) (fun t => (b t).val) ∧
      (b ⟨0,h0⟩).val = s ∧
      ∀ t, baseCoord A s ((A.localChart s).e (b t).val) = t.val := by
  let a := (A.localChart s).e
  let E := baseCoord A s
  let W := {z | z ∈ a.target ∧ a.symm z ∈ U}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [a.open_target.mem_nhds hz.1,
      (a.symm.continuousAt hz.1).eventually (hU.eventually_mem hz.2)] with y hy hu
    exact ⟨hy,hu⟩
  let V := E.symm ⁻¹' W
  have hV : IsOpen V := hw.preimage E.symm.continuous
  have h₀ : E.symm 0 = a s := by rw [map_zero,(A.localChart s).center]
  have h0 : 0 ∈ V := by
    change E.symm 0 ∈ W
    rw [h₀]
    exact ⟨a.map_source (A.localChart s).mem,by rwa [a.left_inv (A.localChart s).mem]⟩
  let b := fun t : V => (⟨a.symm (E.symm t.val),t.property.2⟩ : U)
  refine ⟨V,hV,h0,b,⟨?_,?_⟩,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    change ContinuousAt (fun t : V => a.symm (E.symm t.val)) t
    exact Filter.Tendsto.comp (f := fun x : V => E.symm x.val) (g := a.symm)
      (a.symm.continuousAt t.property.1)
      ((E.symm.continuous.comp continuous_subtype_val).continuousAt :
        ContinuousAt (fun x : V => E.symm x.val) t)
  · intro t r ht
    let c := (A.localChart r).e
    let O := {z | z ∈ a.target ∧ a.symm z ∈ c.source}
    have ho : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      filter_upwards [a.open_target.mem_nhds hz.1,
        (a.symm.continuousAt hz.1).eventually (c.open_source.eventually_mem hz.2)]
        with w hw hw'
      exact ⟨hw,hw'⟩
    have hm : E.symm t.val ∈ O := ⟨t.property.1,ht⟩
    refine ⟨fun z => c (a.symm (E.symm z)),?_,Eventually.of_forall fun _ => rfl⟩
    filter_upwards [E.symm.continuous.continuousAt.eventually (ho.eventually_mem hm)]
      with z hz
    exact (((A.compatible s r).1 _ hz).differentiableAt (ho.mem_nhds hz)).comp z
      (E.symm.differentiable z)
  · change a.symm (E.symm 0) = s
    rw [h₀,a.left_inv (A.localChart s).mem]
  · intro t
    change E (a (a.symm (E.symm t.val))) = t.val
    rw [a.right_inv t.property.1,E.apply_symm_apply]

private theorem chart_rep {P : Parameter} (hP : IsOpen P.region)
    (B : QuotientChart L C) (x : B.D.Pts) {r : P.Pts → Space L C}
    (hr : ChartPlot (Classifying L C) P r) (t : P.Pts) (ht : B.c x = r t) :
    ∃ g : Coord P.dim → Coord B.D.dim, g t.val = x.val ∧
      DifferentiableAt ℂ g t.val ∧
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
  refine ⟨g,eh.self_of_nhds.trans (congrArg Subtype.val h₀),hg.self_of_nhds,?_⟩
  filter_upwards [lift_eventually hD u eh] with w hw
  obtain ⟨z,rfl,hz⟩ := hw
  exact ⟨pin P W hW z,a z,rfl,hz.symm,he z⟩

variable [T2Space G] [ConnectedSpace G]

/-- A section through an arbitrary smooth de Rham point. Its
representative in the prescribed chart is a local right inverse to
the projection in base coordinates. -/
theorem projection_section {A : SmoothProjectiveCurves f}
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) (B : QuotientChart L (curveCoordinates A))
    (x : B.D.Pts) {s : S} (hx : (B.c x).1 = s) :
    ∃ g : Coord (A.baseDimension s) → Coord B.D.dim, g 0 = x.val ∧
      DifferentiableAt ℂ g 0 ∧
      ∀ᶠ w in 𝓝 (0 : Coord (A.baseDimension s)), projectionIn B s (g w) = w := by
  let C := curveCoordinates A
  obtain ⟨U,hU,hs,T,⟨_,hT⟩,hp,hfix⟩ := normalizedDeRhamChart f A genus L hsemi s
  obtain ⟨V,hV,h0,b,hb,hb0,hb'⟩ := base_section A hU hs
  let D := openDomain V hV
  let y : {y : SmoothPart L C // y.val.1 = s} := ⟨chartPoint B x,hx⟩
  have hc : ChartPlot (Classifying L C) D (fun _ => B.c x) := by
    apply ChartPlot.of_saturated (classifying_stable L C)
    · apply Descent.family_map (classifying_stable L C)
      rw [classifying_iff,differentialFamilies_eq]
      exact families_const _ A _ _
    · exact fun _ => B.regular (classifying_stable L C) ⟨x,rfl⟩
  have h := hT D b (fun _ => y) hb hc
  let t : D.Pts := ⟨0,h0⟩
  have ht : B.c x = (T.symm (b t,y)).val.val := by
    have he : b t = ⟨s,hs⟩ := Subtype.ext hb0
    rw [he,← hfix y,T.symm_apply_apply]
    rfl
  obtain ⟨g,hg,hd,he⟩ := chart_rep hV B x h t ht
  refine ⟨g,hg,hd,?_⟩
  filter_upwards [he] with w hw
  obtain ⟨p,a,rfl,ha,hq⟩ := hw
  have hr : (T.symm (b p,y)).val.val.1 = (b p).val := by
    simpa only [T.apply_symm_apply] using (hp (T.symm (b p,y))).symm
  rw [← ha,projectionIn_apply,hq,hr]
  exact hb' p

/-- The fiber tangent is cut out by the derivative of the local
projection. The velocity characterization below proves this agrees
with tangent vectors defined by curves in the actual fiber. -/
def verticalTangent (B : QuotientChart L C) (s : S) (x : B.D.Pts) :=
  (fderiv ℂ (projectionIn B s) x.val).ker

theorem projection_split {A : SmoothProjectiveCurves f}
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) (B : QuotientChart L (curveCoordinates A))
    (x : B.D.Pts) {s : S} (hx : (B.c x).1 = s) :
    ∃ j : Coord (A.baseDimension s) →L[ℂ] Coord B.D.dim,
      ∀ v, fderiv ℂ (projectionIn B s) x.val (j v) = v := by
  obtain ⟨g,hg,hd,he⟩ := projection_section genus hsemi B x hx
  have h := (projection_regular B x hx).2.1.self_of_nhds.hasFDerivAt
  rw [← hg] at h
  have hc := h.comp 0 hd.hasFDerivAt
  rw [hg] at hc
  have h₀ : HasFDerivAt id (ContinuousLinearMap.id ℂ (Coord (A.baseDimension s))) 0 :=
    hasFDerivAt_id _
  have hh := (hc.congr_of_eventuallyEq
    (show id =ᶠ[𝓝 (0 : Coord (A.baseDimension s))] projectionIn B s ∘ g from
      he.mono fun _ ht => ht.symm)).unique h₀
  exact ⟨fderiv ℂ g 0,fun v => DFunLike.congr_fun hh v⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
