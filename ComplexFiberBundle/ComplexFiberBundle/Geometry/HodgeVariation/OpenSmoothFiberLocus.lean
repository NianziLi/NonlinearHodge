import ComplexFiberBundle.Geometry.HodgeVariation.SliceOrbifoldRegular
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicLevelChart
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCurveBase
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
open Marked Marked.FamilyParam Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X Y B : Type*} {n m : ℕ} (O : FiniteSlices X)

/-- The right inverse at the center gives surjectivity at nearby points,
since the new differential composed with it remains invertible. -/
theorem submersive_near {P : Coord n → Coord m} {x : Coord n}
    (ha : AnalyticAt ℂ P x) (hs : Function.Surjective (fderiv ℂ P x)) :
    ∀ᶠ z in 𝓝 x, Function.Surjective (fderiv ℂ P z) := by
  let L := fderiv ℂ P x
  obtain ⟨R,hr⟩ := L.exists_rightInverse_of_surjective (L.range_eq_top_of_surjective hs)
  let g := fun z => (fderiv ℂ P z).comp R
  have hc : ContinuousAt g x :=
    (ha.contDiffAt (n:=∞)).continuousAt_fderiv (by simp) |>.clm_comp continuousAt_const
  have hu : IsUnit (g x) := by
    have h : g x = 1 := hr
    rw [h]
    exact isUnit_one
  filter_upwards [hc.eventually (Units.isOpen.eventually_mem hu)] with z hz
  have h := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (show IsUnit (g z) from hz)).2
  intro y
  obtain ⟨w,hw⟩ := h y
  exact ⟨R w,hw⟩

/-- Cut a locally injective uniformizer by a submersive level, and
read the coordinates on the resulting fiber from all the basic plots. -/
theorem regular_level_at (ho : O.OverlapHol) (j : O.I) (p : (O.dom j).Pts)
    (hinj : ∃ W ∈ 𝓝 p, InjOn (O.w j) W)
    (i : Y → X) (hi : Function.Injective i) {y : Y} (hy : i y = O.w j p)
    {P : Coord (O.d j) → Coord m} (ha : AnalyticAt ℂ P p.val)
    (hs : Function.Surjective (fderiv ℂ P p.val))
    (hp : ∀ᶠ z in 𝓝 p, O.w j z ∈ range i ↔ P z.val = P p.val) :
    RegularPoint (Saturated (inducedPlots O.maps i)) y := by
  obtain ⟨k,u,v,hu,hv₀,au,av,ru,rv,_,_⟩ := level_chart ha hs
  let Q := O.dom j
  have hop : IsOpen Q.region := O.op j
  obtain ⟨D,hD,oD,mD⟩ := mem_nhds_iff.mp (au.eventually_analyticAt.and ru)
  have hn : ∀ᶠ x in 𝓝 p.val, AnalyticAt ℂ v x ∧ v x ∈ D ∧
      (P x = P p.val → u (v x) = x) :=
    av.eventually_analyticAt.and ((av.continuousAt.eventually
      (oD.eventually_mem (show v p.val ∈ D by rwa [hv₀]))).and rv)
  obtain ⟨V,hV,inj⟩ := hinj
  have hv : ∀ᶠ x in 𝓝 p, x ∈ V := hV
  obtain ⟨W,hW,oW,mW⟩ := mem_nhds_iff.mp (hv.and (hp.and
    ((continuous_subtype_val.continuousAt (x:=p)).eventually hn)))
  let U := D ∩ u ⁻¹' (Subtype.val '' W)
  have oU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (oD.mem_nhds hz.1) ((hD hz.1).1.continuousAt
      ((hop.isOpenMap_subtype_val _ oW).mem_nhds hz.2))
  have mU : (0 : Coord k) ∈ U := ⟨mD,p,mW,hu.symm⟩
  let T := openParam U oU
  have hin (z : T.Pts) : u z.val ∈ Q.region := by
    obtain ⟨x,_,e⟩ := z.property.2
    exact e ▸ x.property
  let J : T.Pts → Q.Pts := fun z => ⟨u z.val,hin z⟩
  have hJ (z : T.Pts) : J z ∈ W := by
    obtain ⟨x,hx,e⟩ := z.property.2
    exact (show x = J z from Subtype.ext e) ▸ hx
  have ev (z : T.Pts) : v (J z).val = z.val := (hD z.property.1).2.1
  have cJ : ParamHol T Q J := by
    have hcu : ContinuousOn u U := fun _ h => (hD h.1).1.continuousAt.continuousWithinAt
    exact ⟨(continuousOn_iff_continuous_domRestrict.mp hcu).subtype_mk _,
      fun z => ⟨u,(oU.eventually_mem z.property).mono (fun _ h =>
        (hD h.1).1.differentiableAt),Eventually.of_forall (fun _ => rfl)⟩⟩
  have hw (z : T.Pts) : O.w j (J z) ∈ range i :=
    (hW (hJ z)).2.1.mpr (hD z.property.1).2.2
  choose w he using hw
  let s := inducedPlots O.maps i
  have hst : ParamStable s := fun _ _ _ a h b => O.stable _ _ _ a h b
  have fw : s T w := by
    change O.maps T (i ∘ w)
    rw [show i ∘ w = O.w j ∘ J from funext he]
    exact O.stable Q T (O.w j) J (O.uniformizer j) cJ
  have hwinj : InjOn (O.w j) W := inj.mono fun _ h => (hW h).1
  have wi : Function.Injective w := by
    intro z z' h
    have hz := hwinj (hJ z) (hJ z') ((he z).symm.trans ((congrArg i h).trans (he z')))
    exact Subtype.ext ((ev z).symm.trans ((congrArg (fun x : Q.Pts => v x.val) hz).trans (ev z')))
  have hlow : range w = i ⁻¹' (O.w j '' W) := by
    ext b
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨J z,hJ z,(he z).symm⟩
    · rintro ⟨x,hx,e⟩
      have h := hW hx
      have eq := h.2.2.2.2 (h.2.1.mp ⟨b,e.symm⟩)
      let z : T.Pts := ⟨v x.val,h.2.2.2.1,x,hx,eq.symm⟩
      exact ⟨z,hi ((he z).trans ((congrArg (O.w j) (show J z = x from Subtype.ext eq)).trans e))⟩
  have hwo : PlotOpen s (range w) := by
    rw [hlow]
    exact fun A q hq => (O.chart j).open_restriction W oW A (i ∘ q) hq
  have hread (A : Parameter) (a : A.Pts → T.Pts) (h : s A (w ∘ a)) :
      ParamHol A T a := by
    let L := paramPart Q W oW
    let b : A.Pts → L.Pts := fun t => ⟨(J (a t)).val,J (a t),hJ (a t),rfl⟩
    have hb : ParamHol A L b := by
      apply O.read_restriction ho j W oW hwinj A b
      have eq : (fun t => O.w j (pin Q W oW (b t))) = i ∘ w ∘ a :=
        funext fun t => (he (a t)).symm
      rw [eq]
      exact h
    have hvp (t : A.Pts) : ParamAt A (fun s => (a s).val) t := by
      obtain ⟨f,hf,ef⟩ := hb.2 t
      have hvt : AnalyticAt ℂ v (f t.val) := by
        rw [ef.self_of_nhds]
        exact (hW (hJ (a t))).2.2.1
      refine ⟨v ∘ f,?_,ef.mono fun s hs => (congrArg v hs).trans (ev (a s))⟩
      filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually hvt.eventually_analyticAt]
        with z hz hz'
      exact hz'.differentiableAt.comp z hz
    have hval : Continuous (fun t => (a t).val) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      obtain ⟨g,hg,eg⟩ := hvp t
      exact (hg.self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt).congr eg
    exact ⟨hval.subtype_mk _,hvp⟩
  have hy' : y ∈ range w := ⟨⟨0,mU⟩,hi ((he _).trans
    ((congrArg (O.w j) (show J ⟨0,mU⟩ = p from Subtype.ext hu)).trans hy.symm))⟩
  refine ⟨T,w,oU,wi,hy',fun _ _ hq => saturated_preimage_open hwo hq,?_⟩
  intro A a
  exact ⟨fun ha => Descent.family_map hst A _ (hst T A w a fw ha),
    coordinates_of_saturated hst wi hwo hread a⟩

variable [TopologicalSpace B]

/-- The base coordinate of an actual uniformizer is analytic about
the center, even though its total-space label is only used on the
uniformizer domain. -/
theorem fiber_locus_base_analytic (p : X → B) (N : ComplexBase B) (j : O.I)
    (hp : N.plots (O.dom j) (p ∘ O.w j)) :
    AnalyticAt ℂ (fun z => N.c (p (O.label j 0)) (p (O.label j z))) 0 := by
  let b := p (O.label j 0)
  obtain ⟨f,hf,ef⟩ := hp.2 (O.center j) b (N.mem b)
  obtain ⟨U,hU,oU,mU⟩ := mem_nhds_iff.mp hf
  have ha : AnalyticAt ℂ f 0 := differentiableOn_analyticOnNhd oU
    (fun z hz => (show DifferentiableAt ℂ f z from hU hz).differentiableWithinAt) _ mU
  have hm : Subtype.val '' {z : (O.dom j).Pts | f z.val = N.c b (p (O.w j z))} ∈
      𝓝 (0 : Coord (O.d j)) := (O.op j).isOpenMap_subtype_val.image_mem_nhds ef
  apply ha.congr
  filter_upwards [hm] with z hz
  obtain ⟨a,h,rfl⟩ := hz
  exact h

/-- Regularity in the fixed fibers is an open condition whenever each
point in the locus has a locally injective centered uniformizer whose
base projection is a submersion. The fiber test is needed only at
points actually hit by a uniformizer. -/
theorem open_fiber_locus (p : X → B) (N : ComplexBase B) {V : B → Type*}
    (i : ∀ b, V b → X) (hi : ∀ b, Function.Injective (i b))
    (hr : ∀ b x, x ∈ range (i b) ↔ p x = b)
    (hO : O.OverlapHol) (S : Set X)
    (hgood : ∀ b v, (∃ j z, O.w j z = i b v) →
      RegularPoint (Saturated (inducedPlots O.maps (i b))) v → i b v ∈ S)
    (h : ∀ x ∈ S, ∃ j, O.label j 0 = x ∧ N.plots (O.dom j) (p ∘ O.w j) ∧
      (∃ W ∈ 𝓝 (O.center j), InjOn (O.w j) W) ∧
      Function.Surjective (fderiv ℂ (fun z => N.c (p (O.label j 0)) (p (O.label j z))) 0)) :
    PlotOpen O.maps S := by
  intro A f hf
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨j,hj,hp,⟨V,hV,hV'⟩,hs⟩ := h (f t) ht
  let b := p (O.label j 0)
  let P := fun z => N.c b (p (O.label j z))
  have ha : AnalyticAt ℂ P 0 := O.fiber_locus_base_analytic p N j hp
  have hbase : ∀ᶠ z in 𝓝 (O.center j), p (O.w j z) ∈ (N.c b).source :=
    hp.1.continuousAt.eventually ((N.c b).open_source.eventually_mem (N.mem b))
  have hparam : ∀ᶠ z in 𝓝 (O.center j), AnalyticAt ℂ P z.val ∧
      Function.Surjective (fderiv ℂ P z.val) :=
    (continuous_subtype_val.continuousAt (x:=O.center j)).eventually
      (ha.eventually_analyticAt.and (submersive_near ha hs))
  have hmem : ∀ᶠ z in 𝓝 (O.center j), z ∈ V := hV
  obtain ⟨W,hW,oW,mW⟩ := mem_nhds_iff.mp (hmem.and (hbase.and hparam))
  have incl : O.w j '' W ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    let y := p (O.w j z)
    obtain ⟨v,hv⟩ := (hr y (O.w j z)).mpr rfl
    have eq : ∀ᶠ u in 𝓝 z, O.w j u ∈ range (i y) ↔ P u.val = P z.val := by
      filter_upwards [oW.eventually_mem hz] with u hu
      rw [hr]
      exact ⟨fun e => congrArg (N.c b) e,
        (N.c b).injOn (hW hu).2.1 (hW hz).2.1⟩
    have inj : InjOn (O.w j) W := hV'.mono fun _ hw => (hW hw).1
    have hr' := O.regular_level_at hO j z ⟨W,oW.mem_nhds hz,inj⟩ (i y) (hi y)
      hv (hW hz).2.2.1 (hW hz).2.2.2 eq
    exact hv ▸ hgood y v ⟨j,z,hv.symm⟩ hr'
  have ho := (O.chart j).open_restriction W oW A f hf
  exact mem_of_superset (ho.mem_nhds (show t ∈ f ⁻¹' (O.w j '' W) from
    ⟨O.center j,mW,hj⟩)) (preimage_mono incl)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
end
