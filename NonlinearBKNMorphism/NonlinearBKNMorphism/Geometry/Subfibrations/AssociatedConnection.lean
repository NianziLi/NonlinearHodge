import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedLiftDescent
import NonlinearBKNMorphism.Geometry.Sections.FirstOrder

/-!
# Smoothness of the connection on an associated bundle

We calculate in each fixed principal frame. Differentiating the product
parametrization in the base, group and fibre variables produces the lift,
with group component equal to the negative of the local connection form.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G : ComplexManifold.{u}} {P E : Type u}
    [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    {D : Principal S G P E} {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]

open ClassicalBundles.Principal
open NonlinearHodge.PaperGeometry.AssociatedHiggs

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K

local instance assocReal (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    IsManifold 𝓘(ℝ,T.model) ∞ T.carrier := realAtlasOfComplex _ _



section Principal

theorem form_smooth [IsManifold 𝓘(ℝ,E) ∞ P] (Ω : PrincipalConnection D) :
    ContMDiff (ModelWithCorners.prod J J) K ∞
      (fun t : TangentBundle J P => Ω.omega t.1 t.2) := by
  intro z
  let e := chartAt E z.1
  let f := fun w : E => ((Ω.omega (e.symm w)).comp
    (mfderiv J J e.symm w) : E →L[ℝ] G.model)
  let de := tangentMap J J e
  have hs : z.1 ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hs
  have hd : ContMDiffAt (ModelWithCorners.tangent J) (ModelWithCorners.tangent J) ∞ de z :=
    (show ContMDiffOn J J ∞ e e.source from contMDiffOn_chart).contMDiffAt
      (e.open_source.mem_nhds hs) |>.contMDiffAt_tangentMap (by simp)
  have hf : ContMDiffAt J 𝓘(ℝ,E →L[ℝ] G.model) ∞ f (e z.1) :=
    contMDiffAt_iff_contDiffAt.mpr ((Ω.smooth z.1).contDiffAt (e.open_target.mem_nhds ht))
  have hp : ContMDiff (ModelWithCorners.tangent J) J ∞ (fun t : TangentBundle J E => t.1) :=
    Bundle.contMDiff_proj _
  have h₁ : ContMDiffAt (ModelWithCorners.tangent J) 𝓘(ℝ,E →L[ℝ] G.model) ∞
      (fun t => f (de t).1) z := hf.comp z ((hp _).comp z hd)
  have h₂ : ContMDiffAt (ModelWithCorners.tangent J) J ∞ (fun t => (de t).2) z :=
    (contMDiff_snd_tangentBundle_modelSpace E J _).comp z hd
  refine (h₁.clm_apply h₂).congr_of_eventuallyEq ?_
  have hc : ContMDiff (ModelWithCorners.tangent J) J ∞ (fun t : TangentBundle J P => t.1) :=
    Bundle.contMDiff_proj _
  filter_upwards [(hc z).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hs)]
    with t (h : t.1 ∈ e.source)
  have md : OpenPartialHomeomorph.MDifferentiable J J e := mdifferentiable_chart _
  have hcomp := md.symm_comp_deriv h
  have h₀ : (show E from mfderiv J J e.symm (e t.1) (de t).2) = t.2 :=
    DFunLike.congr_fun hcomp t.2
  change Ω.omega t.1 t.2 =
    Ω.omega (e.symm (e t.1)) (show E from mfderiv J J e.symm (e t.1) (de t).2)
  rw [h₀,e.left_inv h]


open Bundle FiberBundle in
theorem tangent_sub_smooth [IsManifold 𝓘(ℝ,E) ∞ P]
    (H : (t : TangentBundle J P) → TangentSpace J t.1)
    (hH : ContMDiff (ModelWithCorners.tangent J) (ModelWithCorners.tangent J) ∞
      (fun t => (⟨t.1,H t⟩ : TangentBundle J P))) :
    ContMDiff (ModelWithCorners.tangent J) (ModelWithCorners.tangent J) ∞
      (fun t : TangentBundle J P => (⟨t.1,t.2 - H t⟩ : TangentBundle J P)) := by
  intro z
  have hi : ContMDiffAt (ModelWithCorners.tangent J) (ModelWithCorners.tangent J) ∞
      (id : TangentBundle J P → TangentBundle J P) z := contMDiffAt_id
  have hh := hH z
  rw [contMDiffAt_totalSpace_iff] at hi hh ⊢
  refine ⟨hi.1,(hi.2.sub hh.2).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt E (TangentSpace J : P → Type u) z.1
  have hb : z.1 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  filter_upwards [hi.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hb)]
    with t (ht : t.1 ∈ e.baseSet)
  exact (e.linear ℝ ht).map_sub _ _

end Principal


namespace Atlas

variable (C : Atlas D Y) [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

local notation "V" => 𝓘(ℝ,Y.model)
local notation "M" => 𝓘(ℝ,S.model × Y.model)
local notation "N" => ModelWithCorners.prod B V
local notation "U" => ModelWithCorners.prod L V
local notation "c₁" => chartAt G.model (1 : G.carrier)
local notation "o₁" => (c₁) (1 : G.carrier)

/-- The product parametrization from a fixed section frame. -/
def orbitChart (b : S.carrier) (z : (S.carrier × G.model) × Y.carrier) : C.Space :=
  C.orbitClass z.2 (sectionChart D b (C.frame b) z.1)

theorem orbitChart_smooth (b s : S.carrier) (hs : s ∈ (C.frame b).dom) (y : Y.carrier) :
    ContMDiffAt U M ∞ (C.orbitChart b) ((s,o₁),y) := by
  let x := ((s,o₁),y)
  let w := fun z : (S.carrier × G.model) × Y.carrier =>
    (z.1.1,(c₁).symm z.1.2 • z.2)
  have ha : ContMDiff (ModelWithCorners.prod K V) V ∞
      (fun z : G.carrier × Y.carrier => z.1 • z.2) := by
    let _ : ChartedSpace (G.model × Y.model) (G.carrier × Y.carrier) :=
      prodChartedSpace G.model G.carrier Y.model Y.carrier
    rw [← modelWithCornersSelf_prod]
    exact smooth_of_complex C.action_smooth
  have hd : ContMDiffAt K K ∞ (c₁).symm o₁ :=
    contMDiffOn_chart_symm.contMDiffAt ((c₁).open_target.mem_nhds
      ((c₁).map_source (mem_chart_source _ _)))
  have h₁ : ContMDiffAt U L ∞ Prod.fst x := contMDiffAt_fst
  have h₂ : ContMDiffAt U V ∞ Prod.snd x := contMDiffAt_snd
  have h₃ : ContMDiffAt L B ∞ Prod.fst x.1 := contMDiffAt_fst
  have h₄ : ContMDiffAt L K ∞ Prod.snd x.1 := contMDiffAt_snd
  have hw : ContMDiffAt U N ∞ w x :=
    (h₃.comp x h₁).prodMk ((ha _).comp x
      ((hd.comp x (h₄.comp x h₁)).prodMk h₂))
  have hi : ContMDiffAt N M ∞ (C.product b).symm (w x) := by
    let _ : ChartedSpace (S.model × Y.model) (S.carrier × Y.carrier) :=
      prodChartedSpace S.model S.carrier Y.model Y.carrier
    rw [← modelWithCornersSelf_prod]
    exact C.inverse ℝ b (show w x ∈ (C.product b).target from ⟨hs,mem_univ _⟩)
  have he : C.orbitChart b = (C.product b).symm ∘ w :=
    funext fun z => C.orbitClass_right z.2 ((C.frame b).sec z.1.1) ((c₁).symm z.1.2)
  rw [he]
  exact hi.comp x hw


theorem orbitChart_velocity (Ω : PrincipalConnection D)
    (b s : S.carrier) (hs : s ∈ (C.frame b).dom) (y : Y.carrier) (v : S.model) :
    let a := -Ω.omega ((C.frame b).sec s) (mfderiv B J (C.frame b).sec s v)
    mfderiv U M (C.orbitChart b) ((s,o₁),y) ((v,a),0) =
      C.horizontalLift Ω (C.orbitClass y ((C.frame b).sec s)) v := by
  intro a
  let c := atBase D b (C.frame b) s hs
  let e := sectionChart D s c
  have hi : HasMFDerivAt L U (fun z => (z,y)) (s,o₁)
      (ContinuousLinearMap.inl ℝ (S.model × G.model) Y.model) :=
    (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
  have hd := ((C.orbitChart_smooth b s hs y).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (s,o₁) hi
  have he : C.orbitChart b ∘ (fun z => (z,y)) = C.orbitClass y ∘ e := rfl
  have hm := hd.mfderiv
  rw [he,mfderiv_comp (s,o₁) ((C.orbitClass_smooth y _).mdifferentiableAt (by simp))
    (sectionChart_diff D s c)] at hm
  have hp : e (s,o₁) = c.sec s := sectionChart_at_identity D s c s
  have hv : (show E from mfderiv L J e (s,o₁) (v,a)) = chartVelocity D s c v a :=
    sectionChart_velocity D s c v a
  have hw : (show S.model × Y.model from mfderiv J M (C.orbitClass y) (e (s,o₁))
      (show E from mfderiv L J e (s,o₁) (v,a))) =
      mfderiv U M (C.orbitChart b) ((s,o₁),y) ((v,a),0) := DFunLike.congr_fun hm (v,a)
  rw [hp] at hw
  refine hw.symm.trans ((congrArg (fun u : E => (show S.model × Y.model from
    mfderiv J M (C.orbitClass y) (c.sec s) u)) hv).trans ?_)
  exact C.horizontal_descent Ω _ _ _ _
    (projection_velocity D s c v a) ((horizontal_iff D Ω s c v a).mpr rfl)


local notation "TX" => TangentBundle M C.Space
local notation "TM" => ModelWithCorners.tangent M
local notation "TB" => ModelWithCorners.tangent B
local notation "TK" => ModelWithCorners.tangent K
local notation "TJ" => ModelWithCorners.tangent J
local notation "TV" => ModelWithCorners.tangent V

def groupSlot (Ω : PrincipalConnection D) (b : S.carrier) (t : TX) :
    TangentBundle K G.model :=
  let s := C.proj t.1
  let v := mfderiv M B C.proj t.1 t.2
  ⟨o₁,-Ω.omega ((C.frame b).sec s) (mfderiv B J (C.frame b).sec s v)⟩

theorem proj_velocity_smooth :
    ContMDiff TM TB ∞ (tangentMap M B C.proj) :=
  C.smooth_proj.contMDiff_tangentMap (by simp)

theorem groupSlot_smooth (Ω : PrincipalConnection D) (b : S.carrier) (t : TX)
    (ht : t.1 ∈ (C.product b).source) :
    ContMDiffAt TM TK ∞ (C.groupSlot Ω b) t := by
  let _ := D.smoothTotal
  let c := C.frame b
  let d := tangentMap M B C.proj
  have h₀ : (d t).1 ∈ c.dom := ht
  have hc : ContMDiffAt TB TJ ∞ (tangentMap B J c.sec) (d t) :=
    (c.smooth_sec.contMDiffAt (c.open_dom.mem_nhds h₀)).contMDiffAt_tangentMap (by simp)
  let a := fun z : TX =>
    let u := tangentMap B J c.sec (d z)
    (-Ω.omega u.1 u.2)
  have ha : ContMDiffAt TM K ∞ a t :=
    ((form_smooth Ω _).comp t (hc.comp t (C.proj_velocity_smooth t))).neg
  have h : ContMDiff TK TK ∞ (fun z : G.model × G.model =>
      (⟨z.1,z.2⟩ : TangentBundle K G.model)) := by
    rw [chartedSpaceSelf_prod]
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have hh : ContMDiffAt TM K ∞ (fun _ : TX => o₁) t := contMDiffAt_const
  exact (h _).comp t (hh.prodMk ha)


def fiberSlot (b : S.carrier) (t : TX) : TangentBundle V Y.carrier :=
  ⟨(C.product b t.1).2,0⟩

theorem fiberSlot_smooth (b : S.carrier) (t : TX) (ht : t.1 ∈ (C.product b).source) :
    ContMDiffAt TM TV ∞ (C.fiberSlot b) t := by
  have hf : ContMDiffAt M N ∞ (C.product b) t.1 := by
    let _ : ChartedSpace (S.model × Y.model) (S.carrier × Y.carrier) :=
      prodChartedSpace S.model S.carrier Y.model Y.carrier
    rw [← modelWithCornersSelf_prod]
    exact C.forward ℝ b ht
  have hp : ContMDiff TM M ∞ (fun z : TX => z.1) := Bundle.contMDiff_proj _
  have hs : ContMDiff N V ∞ (Prod.snd : S.carrier × Y.carrier → Y.carrier) := contMDiff_snd
  have h : ContMDiff V TV ∞ (fun y : Y.carrier =>
      (⟨y,0⟩ : TangentBundle V Y.carrier)) := Bundle.contMDiff_zeroSection ℝ _
  exact (h _).comp t ((hs _).comp t (hf.comp t (hp t)))

def inputSlots (Ω : PrincipalConnection D) (b : S.carrier) (t : TX) :
    TangentBundle U ((S.carrier × G.model) × Y.carrier) :=
  let s := tangentMap M B C.proj t
  let u := C.groupSlot Ω b t
  let y := C.fiberSlot b t
  ⟨((s.1,u.1),y.1),((s.2,u.2),y.2)⟩

theorem inputSlots_smooth (Ω : PrincipalConnection D) (b : S.carrier) (t : TX)
    (ht : t.1 ∈ (C.product b).source) :
    ContMDiffAt TM (ModelWithCorners.tangent U) ∞ (C.inputSlots Ω b) t := by
  let e := equivTangentBundleProd B S.carrier K G.model
  let f := equivTangentBundleProd L (S.carrier × G.model) V Y.carrier
  have he : ContMDiff (ModelWithCorners.prod TB TK) (ModelWithCorners.tangent L)
      ∞ e.symm := contMDiff_equivTangentBundleProd_symm
  have hf : ContMDiff (ModelWithCorners.prod (ModelWithCorners.tangent L) TV)
      (ModelWithCorners.tangent U) ∞ f.symm := contMDiff_equivTangentBundleProd_symm
  have hg := (he _).comp t ((C.proj_velocity_smooth t).prodMk (C.groupSlot_smooth Ω b t ht))
  exact (hf _).comp t (hg.prodMk (C.fiberSlot_smooth b t ht))


def horizontalProjector (Ω : PrincipalConnection D) (t : TX) : TX :=
  ⟨t.1,C.horizontalLift Ω t.1 (mfderiv M B C.proj t.1 t.2)⟩

theorem horizontal_in_frame (Ω : PrincipalConnection D) (b : S.carrier) (t : TX)
    (ht : t.1 ∈ (C.product b).source) :
    C.horizontalProjector Ω t = tangentMap U M (C.orbitChart b) (C.inputSlots Ω b t) := by
  let s := C.proj t.1
  let y := (C.product b t.1).2
  let v := mfderiv M B C.proj t.1 t.2
  let a := -Ω.omega ((C.frame b).sec s) (mfderiv B J (C.frame b).sec s v)
  have he : C.orbitClass y ((C.frame b).sec s) = t.1 := (C.product b).left_inv ht
  have hp : C.orbitChart b ((s,o₁),y) = t.1 :=
    (congrArg (C.orbitClass y) (sectionChart_at_identity D b (C.frame b) s)).trans he
  have hd : (show S.model × Y.model from
      mfderiv U M (C.orbitChart b) ((s,o₁),y) ((v,a),0)) = C.horizontalLift Ω t.1 v :=
    (C.orbitChart_velocity Ω b s ht y v).trans (congrArg (fun x => C.horizontalLift Ω x v) he)
  change (⟨t.1,C.horizontalLift Ω t.1 v⟩ : TX) =
    ⟨C.orbitChart b ((s,o₁),y), (show S.model × Y.model from
      mfderiv U M (C.orbitChart b) ((s,o₁),y) ((v,a),0))⟩
  rw [hp]
  exact congrArg (fun w : S.model × Y.model => (⟨t.1,w⟩ : TX)) hd.symm


theorem horizontalProjector_smooth (Ω : PrincipalConnection D) :
    ContMDiff TM TM ∞ (C.horizontalProjector Ω) := by
  intro t
  let b := C.proj t.1
  have ht : t.1 ∈ (C.product b).source := C.product_cover t.1
  have hs : ContMDiffAt U M ∞ (C.orbitChart b) (C.inputSlots Ω b t).1 :=
    C.orbitChart_smooth b b ht _
  have hd : ContMDiffAt (ModelWithCorners.tangent U) TM ∞
      (tangentMap U M (C.orbitChart b)) (C.inputSlots Ω b t) :=
    hs.contMDiffAt_tangentMap (by simp)
  refine (hd.comp t (C.inputSlots_smooth Ω b t ht)).congr_of_eventuallyEq ?_
  have hp : ContMDiff TM M ∞ (fun z : TX => z.1) := Bundle.contMDiff_proj _
  filter_upwards [(hp t).continuousAt.preimage_mem_nhds ((C.product b).open_source.mem_nhds ht)]
    with z hz
  exact C.horizontal_in_frame Ω b z hz

/-- Ehresmann connection on the genuine orbit quotient obtained by
descending the horizontal spaces of a principal connection. -/
def connection (Ω : PrincipalConnection D) : Sections.RealConnection S.model Y.model C.proj where
  smoothProjection := C.smooth_proj
  lift x := (C.horizontal_linear Ω x).choose.toLinearMap
  right x v := by
    change mfderiv M B C.proj x ((C.horizontal_linear Ω x).choose v) = v
    rw [(C.horizontal_linear Ω x).choose_spec v]
    exact C.lift_proj Ω x v
  smooth := by
    let H := fun t : TX =>
      (C.horizontal_linear Ω t.1).choose (mfderiv M B C.proj t.1 t.2)
    apply tangent_sub_smooth H
    refine (C.horizontalProjector_smooth Ω).congr ?_
    intro z
    change (⟨z.1,(C.horizontal_linear Ω z.1).choose (mfderiv M B C.proj z.1 z.2)⟩ : TX) =
      C.horizontalProjector Ω z
    exact congrArg (fun w : S.model × Y.model => (⟨z.1,w⟩ : TX))
      ((C.horizontal_linear Ω z.1).choose_spec _)

theorem connection_lift (Ω : PrincipalConnection D) (x : C.Space) (v : S.model) :
    (C.connection Ω).lift x v = C.horizontalLift Ω x v :=
  (C.horizontal_linear Ω x).choose_spec v

theorem connection_descent (Ω : PrincipalConnection D) (p : P) (y : Y.carrier)
    (u : E) (hu : Ω.omega p u = 0) :
    mfderiv J M (C.orbitClass y) p u =
      (C.connection Ω).lift (C.orbitClass y p) (mfderiv J B D.proj p u) :=
  (C.horizontal_descent Ω p y _ u rfl hu).trans (C.connection_lift Ω _ _).symm

end Atlas
end NonlinearBKNMorphism.Subfibrations.Associated
