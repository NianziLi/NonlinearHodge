import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyConnection

/-!
# The real smooth structures before and after the Simpson gauge

The original horizontal sheet is an inverse chart for the flat atlas.
In a normalized gauged chart its coordinate expression is the inverse
gauge action. We compare the two smooth atlases through these actual
local parameterizations and compute the tangent map at their centers.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set
open ComplexFiberBundle.Geometry.HarmonicMetrics HiggsGerms

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.SimpsonGauges

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local instance atlasReal (W : ComplexManifold.{0}) : NormedSpace ℝ W.model :=
  NormedSpace.restrictScalars ℝ ℂ W.model
local instance atlasTower (W : ComplexManifold.{0}) : IsScalarTower ℝ ℂ W.model :=
  IsScalarTower.restrictScalars ℝ ℂ W.model
local instance atlasRealManifold (W : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,W.model) ∞ W.carrier := Subfibrations.realAtlasOfComplex _ _

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    {R : Reduction L} {A : Sheets K} (P : SimpsonGauges R A)

local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "D" => (atlas K)
local notation "Z" => P.gauged.total
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,P.gauged.total.model)
local notation "o₀" => HiggsGerms.center K

open SimpsonRealization.GaugeFrame

def toComplex : X ≃ (Z).carrier :=
  ((D).identity L).symm.trans P.gauged.identify

def flatPoint (s : S) (y : Y) : X :=
  (D).point L ((P.patch s).path (o₀ s)) y

def flatParam (s : S) (y : Y) (z : B × V) : X :=
  (D).point L ((P.patch s).path z.1) ((chartAt V y).symm z.2)

theorem flatPoint_eq (s : S) (y : Y) :
    P.flatPoint s y = (D).identity L (L.bracket (K.toPaths.symm (A.lift s (o₀ s))) y) := rfl

theorem flatParam_center (s : S) (y : Y) :
    P.flatParam s y (o₀ s, chartAt V y y) = P.flatPoint s y := by
  simp only [flatParam,flatPoint,(chartAt V y).left_inv (mem_chart_source _ _)]

theorem toComplex_flatPoint (s : S) (y : Y) :
    P.toComplex (P.flatPoint s y) = P.pointAt s y := (P.pointAt_eq s y).symm

theorem toComplex_flatParam (s : S) (y : Y) :
    P.toComplex ∘ P.flatParam s y = P.flat s y := rfl

theorem flat_center (s : S) (y : Y) :
    P.flat s y (o₀ s, chartAt V y y) = P.pointAt s y := by
  rw [← P.toComplex_flatParam,Function.comp_apply,P.flatParam_center,P.toComplex_flatPoint]

theorem flatPoint_surjective (x : X) : ∃ s y, P.flatPoint s y = x := by
  obtain ⟨t,rfl⟩ := ((D).identity L).surjective x
  exact ⟨_,_,congrArg ((D).identity L) ((R.bundle R.regular).fiber_eq A t)⟩

def flatChart (s : S) (y : Y) :=
  (D).localChart L ((P.patch s).path (o₀ s)) s y

theorem flatChart_center (s : S) (y : Y) :
    (o₀ s,chartAt V y y) ∈ (P.flatChart s y).target := by
  let p := (P.patch s).path (o₀ s)
  refine ⟨⟨(chartAt B s).map_source (mem_chart_source _ _),
    (chartAt V y).map_source (mem_chart_source _ _)⟩,?_,mem_univ _⟩
  change (chartAt B s).symm (o₀ s) ∈ (D).sheet p
  rw [← (P.patch s).lift (o₀ s) (P.patch s).center]
  exact (D).sheet_center p

theorem flatParam_eq_chart (s : S) (y : Y) :
    P.flatParam s y =ᶠ[𝓝 (o₀ s,chartAt V y y)] (P.flatChart s y).symm := by
  let p := (P.patch s).path (o₀ s)
  have ha : ContinuousAt (fun z : B × V => (P.patch s).path z.1) (o₀ s,chartAt V y y) :=
    ((P.patch s).regular.continuousAt ((P.patch s).isOpen.mem_nhds
      (P.patch s).center)).comp (f := Prod.fst) continuousAt_fst
  filter_upwards [ha.eventually ((D).point_near L p),
    continuousAt_fst.eventually ((P.patch s).isOpen.eventually_mem (P.patch s).center)]
    with z hz hz'
  refine (hz ((chartAt V y).symm z.2)).trans ?_
  exact congrArg (fun t => ((D).chart L p).symm (t,(chartAt V y).symm z.2))
    ((P.patch s).lift z.1 hz')

theorem flatParam_smooth (s : S) (y : Y) :
    ContMDiffAt IX IX ∞ (P.flatParam s y) (o₀ s,chartAt V y y) := by
  have hd : ContMDiffAt IX IX ∞ (P.flatChart s y).symm (o₀ s,chartAt V y y) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      ((D).localChart_mem L _ _ _)) (P.flatChart_center s y)
  exact hd.congr_of_eventuallyEq (P.flatParam_eq_chart s y)

theorem flatParam_localDiffeomorph (s : S) (y : Y) :
    IsLocalDiffeomorphAt IX IX ∞ (P.flatParam s y) (o₀ s,chartAt V y y) := by
  let e := P.flatChart s y
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (P.flatParam_eq_chart s y)
  let d := e.symm.restrOpen U ho
  have hm := IsManifold.subset_maximalAtlas (I := IX) (n := ∞)
    ((D).localChart_mem L ((P.patch s).path (o₀ s)) s y)
  have hf : ContMDiffOn IX IX ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas hm
  have hg : ContMDiffOn IX IX ∞ e e.source := contMDiffOn_of_mem_maximalAtlas hm
  refine ⟨{
    toPartialEquiv := d.toPartialEquiv
    open_source := d.open_source
    open_target := d.open_target
    contMDiffOn_toFun := hf.mono (fun _ hz => hz.1)
    contMDiffOn_invFun := hg.mono (fun _ hz => hz.1) },
    ⟨P.flatChart_center s y,hx⟩,fun _ hz => hU hz.2⟩

private theorem smooth_action_coordinates (s : S) (y : Y) (f : B → R.p.G.carrier)
    (hf : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,R.p.G.model) ∞ f (o₀ s)) (h : f (o₀ s) = 1) :
    let _ := L.analyticAction R.p
    ContDiffAt ℝ ∞ (backward R.p.G L.Y f y) (o₀ s,chartAt V y y) := by
  let _ := L.analyticAction R.p
  let a := chartAt R.p.G.model (1 : R.p.G.carrier)
  let c := chartAt V y
  let m := fun z : B × V => (a (f z.1),z.2)
  let b := (o₀ s,c y)
  let H := fun t : R.p.G.model × V => c (a.symm t.1 • c.symm t.2)
  have he : f (o₀ s) ∈ a.source := by rw [h]; exact mem_chart_source _ _
  have hg : ContMDiffAt 𝓘(ℝ,R.p.G.model) 𝓘(ℝ,R.p.G.model) ∞ a (f (o₀ s)) :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds he)
  have hd : ContDiffAt ℝ ∞ (a ∘ f) (o₀ s) :=
    contMDiffAt_iff_contDiffAt.mp (hg.comp (o₀ s) hf)
  have hm : ContDiffAt ℝ ∞ m b :=
    (hd.comp b contDiffAt_fst).prodMk contDiffAt_snd
  have hy := holomorphic_action_charts R.p.G L.Y (L.analyticHolomorphic R.p)
  have hs : (1 : R.p.G.carrier) • y ∈ c.source := by rw [one_smul]; exact mem_chart_source _ _
  have hH : ContDiffAt ℂ ∞ H (m b) := by
    simp only [m,b,h]
    exact (hy 1 y y hs).2
  apply (contDiffAt_fst.prodMk ((hH.restrict_scalars ℝ).comp b hm)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun z : B × V => f z.1) b :=
    hf.continuousAt.comp (f := Prod.fst) continuousAt_fst
  filter_upwards [hc.eventually (a.open_source.eventually_mem he)] with z hz
  change (z.1,c (f z.1 • c.symm z.2)) = (z.1,c (a.symm (a (f z.1)) • c.symm z.2))
  rw [a.left_inv hz]

theorem backward_smooth (s : S) (y : Y) :
    let _ := L.analyticAction R.p
    ContDiffAt ℝ ∞ (backward R.p.G L.Y (P.g s) y) (o₀ s,chartAt V y y) :=
  smooth_action_coordinates s y (P.g s) (P.equations s _ (P.mem s)).2.1 (P.normalized s)

theorem direct_smooth (s : S) (y : Y) :
    let _ := L.analyticAction R.p
    ContDiffAt ℝ ∞ (direct R.p.G L.Y (P.g s) y) (o₀ s,chartAt V y y) := by
  let _ := L.analyticAction R.p
  let _ : LieGroup 𝓘(ℝ,R.p.G.model) ∞ R.p.G.carrier := R.p.realLie
  exact smooth_action_coordinates s y (fun z => (P.g s z)⁻¹)
    (P.equations s _ (P.mem s)).2.1.inv (by rw [P.normalized,inv_one])

theorem flat_smooth (s : S) (y : Y) :
    ContMDiffAt IX IZ ∞ (P.flat s y) (o₀ s,chartAt V y y) := by
  let _ := L.analyticAction R.p
  let c := chartAt (Z).model (P.pointAt s y)
  let b := (o₀ s,chartAt V y y)
  have hc : P.flat s y b ∈ c.source := by rw [show P.flat s y b = _ from P.flat_center s y]; exact mem_chart_source _ _
  have hm : ContMDiffAt IX IZ ∞ (c ∘ P.flat s y) b :=
    contMDiffAt_iff_contDiffAt.mpr ((P.direct_smooth s y).congr_of_eventuallyEq (P.in_gauge s y))
  have ht := c.map_source hc
  have hi : ContMDiffAt IZ IZ ∞ c.symm (c (P.flat s y b)) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds ht)
  apply (hi.comp b hm).congr_of_eventuallyEq
  filter_upwards [(P.flat_continuous s y).eventually (c.open_source.eventually_mem hc)]
    with z hz using (c.left_inv hz).symm

theorem toComplex_smooth : ContMDiff IX IZ ∞ P.toComplex := by
  intro x
  obtain ⟨s,y,rfl⟩ := P.flatPoint_surjective x
  let b := (o₀ s,chartAt V y y)
  let h := P.flatParam_localDiffeomorph s y
  have hh : ContMDiffAt IX IX ∞ h.localInverse (P.flatParam s y b) :=
    h.contMDiffAt_localInverse
  have hf : ContMDiffAt IX IZ ∞ (P.flat s y) (h.localInverse (P.flatParam s y b)) := by
    rw [h.localInverse_left_inv h.localInverse_mem_target]
    exact P.flat_smooth s y
  rw [← P.flatParam_center s y]
  apply (hf.comp _ hh).congr_of_eventuallyEq
  filter_upwards [h.localInverse_eventuallyEq_right] with z hz
  exact congrArg P.toComplex hz.symm

theorem fromComplex_smooth : ContMDiff IZ IX ∞ P.toComplex.symm := by
  let _ := L.analyticAction R.p
  intro x
  obtain ⟨t,rfl⟩ := P.toComplex.surjective x
  obtain ⟨s,y,rfl⟩ := P.flatPoint_surjective t
  rw [P.toComplex_flatPoint]
  let x := P.pointAt s y
  let c := chartAt (Z).model x
  let f : (Z).model → B × V := backward R.p.G L.Y (P.g s) y
  have hx : x ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt IZ IZ ∞ c x := contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
  have h₀ : c x = (o₀ s,chartAt V y y) := P.center_pointAt s y
  have hf : ContMDiffAt IZ IX ∞ f (c x) := by
    rw [h₀]
    exact contMDiffAt_iff_contDiffAt.mpr (P.backward_smooth s y)
  have hd : ContMDiffAt IX IX ∞ (P.flatParam s y) (f (c x)) := by
    rw [h₀,show f (o₀ s,chartAt V y y) = _ from
      backward_center R.p.G L.Y (P.g s) y (P.normalized s)]
    exact P.flatParam_smooth s y
  have he : ∀ᶠ w in 𝓝 (c x), P.flat s y (f w) = c.symm w := by
    rw [h₀]
    exact P.out_of_gauge s y
  apply (hd.comp x (hf.comp x hc)).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hx,hc.continuousAt.eventually he] with z hz hz'
  apply P.toComplex.injective
  rw [P.toComplex.apply_symm_apply]
  exact (hz'.trans (c.left_inv hz)).symm

theorem flat_derivative (s : S) (y : Y) :
    let _ := L.analyticAction R.p
    mfderiv IX IZ (P.flat s y) (o₀ s,chartAt V y y) =
      (derivative R.p.G L.Y (P.g s) y (o₀ s)).toContinuousLinearMap := by
  let _ := L.analyticAction R.p
  let _ : LieGroup 𝓘(ℂ,R.p.G.model) ∞ R.p.G.carrier := LieGroup.of_le le_top
  have hy := holomorphic_action_charts R.p.G L.Y (L.analyticHolomorphic R.p)
  have h := (hasDeriv R.p.G L.Y (P.g s) y (P.normalized s) hy
    (P.equations s _ (P.mem s)).2.1).congr_of_eventuallyEq (P.in_gauge s y)
  have hd := (P.flat_smooth s y).mdifferentiableAt (by simp)
  unfold mfderiv
  rw [ite_eq_left hd]
  let b := (o₀ s,chartAt V y y)
  change fderivWithin ℝ (chartAt (Z).model (P.flat s y b) ∘ P.flat s y)
    (range (id : B × V → B × V)) b = _
  rw [show P.flat s y b = _ from P.flat_center s y,range_id,fderivWithin_univ]
  exact h.fderiv

theorem toComplex_derivative (s : S) (y : Y) (u : B × V) :
    let _ := L.analyticAction R.p
    mfderiv IX IZ P.toComplex (P.flatPoint s y)
      (mfderiv IX IX (P.flatParam s y) (o₀ s,chartAt V y y) u) =
        derivative R.p.G L.Y (P.g s) y (o₀ s) u := by
  let _ := L.analyticAction R.p
  have h := mfderiv_comp (o₀ s,chartAt V y y)
    (P.toComplex_smooth.mdifferentiable (by simp) _)
    ((P.flatParam_smooth s y).mdifferentiableAt (by simp))
  rw [P.toComplex_flatParam,P.flat_derivative,P.flatParam_center] at h
  exact DFunLike.congr_fun h.symm u

open ComplexCoordinates

private theorem slice_derivative {T N : Type} [TopologicalSpace T] [NormedAddCommGroup N]
    [NormedSpace ℝ N] [ChartedSpace N T] [IsManifold 𝓘(ℝ,N) ∞ T]
    (s : S) (y : Y) (t : T) (j : N → B × V) (J : N →L[ℝ] B × V)
    (hj : HasFDerivAt j J (chartAt N t t))
    (hb : j (chartAt N t t) = (o₀ s,chartAt V y y)) (f : T → X)
    (he : P.flatParam s y ∘ (j ∘ chartAt N t) =ᶠ[𝓝 t] f) (v : N) :
    realD (B × V) (B × V) (P.flatParam s y) (o₀ s,chartAt V y y) (J v) =
      realD N (B × V) f t v := by
  have ha : MDifferentiableAt 𝓘(ℝ,N) 𝓘(ℝ,N) (chartAt N t) t :=
    (mdifferentiable_chart t).mdifferentiableAt (mem_chart_source _ _)
  have hi : realD N N (chartAt N t) t = ContinuousLinearMap.id ℝ N :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,N)) (x := t)
  have hk : MDifferentiableAt 𝓘(ℝ,N) IX j (chartAt N t t) :=
    mdifferentiableAt_iff_differentiableAt.mpr hj.differentiableAt
  have hf : MDifferentiableAt IX IX (P.flatParam s y) ((j ∘ chartAt N t) t) := by
    rw [Function.comp_apply,hb]
    exact (P.flatParam_smooth s y).mdifferentiableAt (by simp)
  have h : realD N (B × V) (P.flatParam s y ∘ (j ∘ chartAt N t)) t =
      realD N (B × V) f t := realD_congr he
  rw [realD_comp t hf (hk.comp t ha),realD_comp t hk ha,realD_model,hj.fderiv,hi,
    Function.comp_apply,hb] at h
  exact DFunLike.congr_fun h v

theorem flatParam_horizontal (s : S) (y : Y) (v : B) :
    realD (B × V) (B × V) (P.flatParam s y) (o₀ s,chartAt V y y) (v,0) = (v,0) := by
  let p := (P.patch s).path (o₀ s)
  let j := fun b : B => (b,chartAt V y y)
  have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ B V) (chartAt B s s) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hp : (D).π p = s := ((P.patch s).lift _ (P.patch s).center).trans
    ((chartAt B s).left_inv (mem_chart_source _ _))
  have he : P.flatParam s y ∘ (j ∘ chartAt B s) =ᶠ[𝓝 s] (D).leaf L p y := by
    have ht := mem_chart_source B s
    have hc : ContinuousAt (j ∘ chartAt B s) s :=
      hj.continuousAt.comp ((chartAt B s).continuousAt ht)
    filter_upwards [hc.eventually (P.flatParam_eq_chart s y),
      (chartAt B s).open_source.eventually_mem ht] with t h h'
    refine h.trans ?_
    change (D).point L ((D).branch p ((chartAt B s).symm (chartAt B s t)))
      ((chartAt V y).symm (chartAt V y y)) = _
    rw [(chartAt B s).left_inv h',(chartAt V y).left_inv (mem_chart_source _ _)]
    rfl
  have hh : realD B (B × V) ((D).leaf L p y) ((D).π p) v = (v,0) :=
    ((D).horizontal_point L p y v).symm.trans ((D).horizontal_eq_inl L _ v)
  rw [hp] at hh
  exact (P.slice_derivative s y s j _ hj rfl _ he v).trans hh

theorem flatParam_vertical (s : S) (y : Y) (w : V) :
    realD (B × V) (B × V) (P.flatParam s y) (o₀ s,chartAt V y y) (0,w) =
      realD V (B × V) ((D).point L ((P.patch s).path (o₀ s))) y w := by
  let j := fun u : V => (o₀ s,u)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ B V) (chartAt V y y) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  apply P.slice_derivative s y y j _ hj rfl
  filter_upwards [(chartAt V y).open_source.eventually_mem (mem_chart_source _ _)] with t ht
  exact congrArg ((D).point L ((P.patch s).path (o₀ s))) ((chartAt V y).left_inv ht)

theorem flatParam_derivative [Nonempty L.Y.carrier] (s : S) (y : Y) (v : B) (w : V) :
    mfderiv IX IX (P.flatParam s y) (o₀ s,chartAt V y y) (v,w) =
      (v,0) + (show B × V from ((development K L).vf (K.toPaths.symm (A.lift s (o₀ s))) y w).val) := by
  change realD (B × V) (B × V) (P.flatParam s y) (o₀ s,chartAt V y y) (v,w) =
    (v,0) + realD V (B × V) ((D).point L ((P.patch s).path (o₀ s))) y w
  rw [show (v,w) = (v,0) + (0,w) by simp,map_add,P.flatParam_horizontal,P.flatParam_vertical]

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.SimpsonGauges
