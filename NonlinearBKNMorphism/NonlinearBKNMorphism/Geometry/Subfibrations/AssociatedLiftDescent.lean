import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedHorizontal
import NonlinearBKNMorphism.Geometry.ClassicalBundles.SectionExponential

/-!
# Descent of horizontal vectors through the orbit quotient

A tangent vector projecting to v and annihilated by the principal
connection form maps under p ↦ [p,y] to the associated lift of v,
for every representative of the orbit. In particular the lift is
independent of the representative and the local section used to compute it.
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

local instance baseReal (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    IsManifold 𝓘(ℝ,T.model) ∞ T.carrier := realAtlasOfComplex _ _

section Principal

variable (D) (Ω : PrincipalConnection D) (s : S.carrier) (c : Frame D s)

theorem projection_velocity (v : S.model) (a : G.model) :
    mfderiv J B D.proj (c.sec s) (chartVelocity D s c v a) = v := by
  let e := sectionChart D s c
  let b := chartAt G.model (1 : G.carrier) 1
  have hp : e (s,b) = c.sec s := sectionChart_at_identity D s c s
  have he : HasMFDerivAt J B D.proj (e (s,b)) (mfderiv J B D.proj (c.sec s)) := by
    rw [hp]
    exact (D.smoothProj _).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have hh : (Prod.fst : S.carrier × G.model → S.carrier) =ᶠ[𝓝 (s,b)] D.proj ∘ e := by
    filter_upwards [e.open_source.eventually_mem (sectionChart_mem D s c)] with z hz
    change z.1 = D.proj (D.right _ _)
    rw [D.over,c.over z.1 hz.1]
  have hd := (he.comp _ (sectionChart_diff D s c).hasMFDerivAt).congr_of_eventuallyEq hh
  rw [← sectionChart_velocity]
  exact DFunLike.congr_fun (hd.mfderiv.symm.trans
    (hasMFDerivAt_fst (I := B) (I' := K) (s,b)).mfderiv) (v,a)

theorem horizontal_unique (v : S.model) (u : E)
    (hv : mfderiv J B D.proj (c.sec s) u = v) (hu : Ω.omega (c.sec s) u = 0) :
    u = chartVelocity D s c v (-sectionForm D Ω s c v) := by
  let _ := D.smoothTotal
  have he : (sectionChart D s c).MDifferentiable L J :=
    ⟨(smooth_parametrization D s c).mdifferentiableOn (by simp),
      (smooth_parameters D s c).mdifferentiableOn (by simp)⟩
  obtain ⟨⟨w,a⟩,h⟩ := he.mfderiv_surjective (sectionChart_mem D s c) u
  have hw : chartVelocity D s c w a = u :=
    (sectionChart_velocity D s c w a).symm.trans h
  have hw' : w = v := (projection_velocity D s c w a).symm.trans
    ((congrArg (mfderiv J B D.proj (c.sec s)) hw).trans hv)
  have ha : a = -sectionForm D Ω s c w :=
    (horizontal_iff D Ω s c w a).mp ((congrArg (Ω.omega (c.sec s)) hw).trans hu)
  rw [← hw,ha,hw']


theorem right_smooth (g : G.carrier) :
    ContMDiff J J ∞ (fun p => D.right p g) :=
  D.smoothRight.comp (contMDiff_id.prodMk contMDiff_const)

theorem right_projection (p : P) (g : G.carrier) (u : E) :
    mfderiv J B D.proj (D.right p g)
      (mfderiv J J (fun z => D.right z g) p u) =
    mfderiv J B D.proj p u := by
  have h := mfderiv_comp p (D.smoothProj.mdifferentiable (by simp) _)
    ((right_smooth D g).mdifferentiable (by simp) p)
  have he : D.proj ∘ (fun z => D.right z g) = D.proj :=
    funext fun z => D.over z g
  rw [he] at h
  exact DFunLike.congr_fun h.symm u

end Principal


namespace Atlas

variable (C : Atlas D Y) [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

local notation "V" => 𝓘(ℝ,Y.model)
local notation "M" => 𝓘(ℝ,S.model × Y.model)
local notation "N" => ModelWithCorners.prod B V

def orbitClass (y : Y.carrier) (p : P) : C.Space := q D Y p y

omit [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] in
theorem orbitClass_right (y : Y.carrier) (p : P) (g : G.carrier) :
    C.orbitClass y (D.right p g) = C.orbitClass (g • y) p :=
  by
    symm
    apply Quotient.sound
    exact ⟨g,rfl,rfl⟩

theorem orbitClass_smooth (y : Y.carrier) : ContMDiff J M ∞ (C.orbitClass y) := by
  intro p
  let s := D.proj p
  let c := C.frame s
  let e := C.product s
  let g := fun t : P => (D.proj t,c.coord t • y)
  have hx : D.proj p ∈ c.dom := c.mem
  have hn : D.proj ⁻¹' c.dom ∈ 𝓝 p :=
    (D.smoothProj p).continuousAt.preimage_mem_nhds (c.open_dom.mem_nhds hx)
  have hc := c.smooth_coord.contMDiffAt hn
  have hm : ContMDiff (ModelWithCorners.prod K V) V ∞
      (fun z : G.carrier × Y.carrier => z.1 • z.2) := by
    let _ : ChartedSpace (G.model × Y.model) (G.carrier × Y.carrier) :=
      prodChartedSpace G.model G.carrier Y.model Y.carrier
    rw [← modelWithCornersSelf_prod]
    exact smooth_of_complex C.action_smooth
  have hg : ContMDiffAt J N ∞ g p :=
    (D.smoothProj p).prodMk ((hm _).comp p (hc.prodMk contMDiffAt_const))
  have hi : ContMDiffAt N M ∞ e.symm (g p) := by
    let _ : ChartedSpace (S.model × Y.model) (S.carrier × Y.carrier) :=
      prodChartedSpace S.model S.carrier Y.model Y.carrier
    rw [← modelWithCornersSelf_prod]
    exact C.inverse ℝ s (show g p ∈ e.target from ⟨hx,mem_univ _⟩)
  apply (hi.comp p hg).congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  have he : e (C.orbitClass y z) = g z := chart_quotient D Y c C.action z y hz
  exact (e.left_inv (show C.orbitClass y z ∈ e.source from hz)).symm.trans
    (congrArg e.symm he)


def orbitVelocity (y : Y.carrier) (s : S.carrier) :
    E →L[ℝ] S.model × Y.model :=
  mfderiv J N ((C.product s) ∘ C.orbitClass y) ((C.frame s).sec s)

omit [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] in
theorem product_at_sec (s : S.carrier) (y : Y.carrier) :
    C.product s (C.orbitClass y ((C.frame s).sec s)) = (s,y) :=
  Prod.ext ((C.frame s).over s (C.frame s).mem)
    (readFiber_section D Y _ s y (C.frame s).mem)

theorem orbitVelocity_diff (y : Y.carrier) (s : S.carrier) :
    HasMFDerivAt J N ((C.product s) ∘ C.orbitClass y) ((C.frame s).sec s)
      (C.orbitVelocity y s) := by
  have h : C.orbitClass y ((C.frame s).sec s) ∈ (C.product s).source := by
    change D.proj ((C.frame s).sec s) ∈ (C.frame s).dom
    rw [(C.frame s).over s (C.frame s).mem]
    exact (C.frame s).mem
  exact (((C.product_diff ℝ s).mdifferentiableAt h).comp _
    ((C.orbitClass_smooth y).mdifferentiable (by simp) _)).hasMFDerivAt

theorem section_component (y : Y.carrier) (s : S.carrier) (v : S.model) :
    C.orbitVelocity y s (mfderiv B J (C.frame s).sec s v) = (v,0) := by
  let c := C.frame s
  have h := (c.smooth_sec.contMDiffAt (c.open_dom.mem_nhds c.mem)).mdifferentiableAt (by simp)
  have he : (fun t => (t,y)) =ᶠ[𝓝 s] ((C.product s) ∘ C.orbitClass y) ∘ c.sec := by
    filter_upwards [c.open_dom.eventually_mem c.mem] with t ht
    exact Prod.ext (c.over t ht).symm (readFiber_section D Y c t y ht).symm
  have hd := ((C.orbitVelocity_diff y s).comp s h.hasMFDerivAt).congr_of_eventuallyEq he
  have hv : HasMFDerivAt B N (fun t => (t,y)) s (ContinuousLinearMap.inl ℝ S.model Y.model) :=
    (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
  exact DFunLike.congr_fun (hd.mfderiv.symm.trans hv.mfderiv) v


private theorem cast_velocity {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {x z : X} (h : x = z) (v : TangentSpace J x) :
    (show E from cast (congrArg (fun w => TangentSpace J w) h) v) = v := by
  subst z
  rfl

theorem vertical_component (y : Y.carrier) (s : S.carrier) (a : G.model) :
    C.orbitVelocity y s (verticalVelocity D ((C.frame s).sec s) a) =
      ((0 : S.model),show Y.model from mfderiv K V (fun g : G.carrier => g • y) 1 a) := by
  let c := C.frame s
  let p := c.sec s
  let e := C.product s
  let f := fun g : G.carrier => g • y
  have hd : HasMFDerivAt J N (e ∘ C.orbitClass y) (D.right p 1) (C.orbitVelocity y s) := by
    rw [D.right_one]
    exact C.orbitVelocity_diff y s
  have hr : MDifferentiable K J (D.right p) :=
    (D.smoothRight.mdifferentiable (by simp)).comp
      (mdifferentiable_const.prodMk mdifferentiable_id)
  have hp : MDifferentiable K V f := (smooth_of_complex
    (holomorphic_smooth (show MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model) f from
      C.action.comp (mdifferentiable_id.prodMk mdifferentiable_const)))).mdifferentiable (by simp)
  have he : (fun g => (s,f g)) =ᶠ[𝓝 1] (e ∘ C.orbitClass y) ∘ D.right p := by
    filter_upwards with g
    change (s,f g) = e (C.orbitClass y (D.right p g))
    rw [C.orbitClass_right]
    exact (C.product_at_sec s (g • y)).symm
  have h₁ := ((hd.comp 1 (hr 1).hasMFDerivAt).congr_of_eventuallyEq he).mfderiv
  have h₂ := ((hasMFDerivAt_const (I := K) (I' := B) s (1 : G.carrier)).prodMk
    (hp 1).hasMFDerivAt).mfderiv
  refine (congrArg (C.orbitVelocity y s) (cast_velocity (D.right_one p)
    (mfderiv K J (D.right p) 1 a))).trans ?_
  exact DFunLike.congr_fun (h₁.symm.trans h₂) a


theorem velocity_horizontal (Ω : PrincipalConnection D) (s : S.carrier) (y : Y.carrier)
    (v : S.model) :
    C.orbitVelocity y s
      (chartVelocity D s (C.frame s) v (-sectionForm D Ω s (C.frame s) v)) =
        (v,tau (localAction G Y y) 0 (sectionForm D Ω s (C.frame s) v)) := by
  let a := sectionForm D Ω s (C.frame s) v
  let p := fun g : G.carrier => g • y
  have hp : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model) p :=
    C.action.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hr := (smooth_of_complex (holomorphic_smooth hp)).mdifferentiable (by simp)
  let d : G.model →L[ℝ] Y.model := mfderiv K V p 1
  have h : d (-a) = tau (localAction G Y y) 0 a :=
    (map_neg d a).trans ((congrArg (fun w : Y.model => -w)
      (real_mfderiv_complex (hp 1) (hr 1) a)).trans (tau_center C.action y a).symm)
  change C.orbitVelocity y s ((show E from mfderiv B J (C.frame s).sec s v) +
    (show E from verticalVelocity D ((C.frame s).sec s) (-a))) = _
  rw [map_add,C.section_component,C.vertical_component]
  exact Prod.ext (add_zero _) ((zero_add _).trans h)


theorem horizontal_at_section (Ω : PrincipalConnection D) (s : S.carrier) (y : Y.carrier)
    (v : S.model) (u : E)
    (hv : mfderiv J B D.proj ((C.frame s).sec s) u = v)
    (hu : Ω.omega ((C.frame s).sec s) u = 0) :
    mfderiv J M (C.orbitClass y) ((C.frame s).sec s) u =
      C.horizontalLift Ω (C.orbitClass y ((C.frame s).sec s)) v := by
  let c := C.frame s
  let x := C.orbitClass y (c.sec s)
  have hs : C.proj x = s := c.over s c.mem
  have hx : x ∈ (C.product s).source :=
    show C.proj x ∈ c.dom by rw [hs]; exact c.mem
  have h₁ := C.velocity_lift Ω x v
  dsimp only at h₁
  rw [hs,C.product_at_sec s y] at h₁
  have h₂ := mfderiv_comp (c.sec s)
    ((C.product_diff ℝ s).mdifferentiableAt hx)
    ((C.orbitClass_smooth y).mdifferentiable (by simp) (c.sec s))
  apply (C.velocity_bijective ℝ s hx).1
  refine (DFunLike.congr_fun h₂.symm u).trans ?_
  change C.orbitVelocity y s u = _
  rw [horizontal_unique D Ω s c v u hv hu]
  exact (C.velocity_horizontal Ω s y v).trans h₁.symm

theorem right_velocity (y : Y.carrier) (p : P) (g : G.carrier) (u : E) :
    mfderiv J M (C.orbitClass y) (D.right p g)
      (mfderiv J J (fun z => D.right z g) p u) =
      mfderiv J M (C.orbitClass (g • y)) p u := by
  have h := mfderiv_comp p ((C.orbitClass_smooth y).mdifferentiable (by simp) _)
    ((right_smooth D g).mdifferentiable (by simp) p)
  have he : C.orbitClass y ∘ (fun z => D.right z g) = C.orbitClass (g • y) :=
    funext fun z => C.orbitClass_right y z g
  rw [he] at h
  exact DFunLike.congr_fun h.symm u


/-- The differential of p ↦ [p,y] carries every principal horizontal
vector to the associated lift. Neither the point nor its representative
is required to be on a chosen local section. -/
theorem horizontal_descent (Ω : PrincipalConnection D) (p : P) (y : Y.carrier)
    (v : S.model) (u : E)
    (hv : mfderiv J B D.proj p u = v) (hu : Ω.omega p u = 0) :
    mfderiv J M (C.orbitClass y) p u = C.horizontalLift Ω (C.orbitClass y p) v := by
  let s := D.proj p
  let c := C.frame s
  let g := (c.coord p)⁻¹
  let z := c.coord p • y
  let w : E := mfderiv J J (fun r => D.right r g) p u
  have h₀ : D.right p g = c.sec s := by
    have h := congrArg (fun r => D.right r g) (c.recover p c.mem)
    change D.right (D.right (c.sec s) (c.coord p)) g = _ at h
    rw [D.right_mul,show c.coord p * g = 1 from mul_inv_cancel _,D.right_one] at h
    exact h.symm
  have h₁ : g • z = y := inv_smul_smul _ _
  have hp : mfderiv J B D.proj (c.sec s) w = v := by
    rw [← h₀]
    exact (right_projection D p g u).trans hv
  have hz : Ω.omega (c.sec s) w = 0 := by
    rw [← h₀]
    exact (Ω.equivariant p g u).trans (by
      rw [hu]
      exact map_zero (show G.model →L[ℝ] G.model from
        mfderiv K K (fun k : G.carrier => g⁻¹ * k * g) 1))
  have he : C.orbitClass z (c.sec s) = C.orbitClass y p := by
    rw [← h₀,C.orbitClass_right,h₁]
  have hd : (show S.model × Y.model from mfderiv J M (C.orbitClass z) (D.right p g) w) =
      mfderiv J M (C.orbitClass (g • z)) p u := C.right_velocity z p g u
  rw [h₀,h₁] at hd
  exact hd.symm.trans ((C.horizontal_at_section Ω s z v w hp hz).trans
    (congrArg (fun x => C.horizontalLift Ω x v) he))

/-- This characterization by the quotient differential is global. -/
theorem horizontal_iff_representative (Ω : PrincipalConnection D) (x : C.Space)
    (v : S.model) (w : S.model × Y.model) :
    C.horizontalLift Ω x v = w ↔
      ∃ p y, ∃ u : E, C.orbitClass y p = x ∧ mfderiv J B D.proj p u = v ∧
        Ω.omega p u = 0 ∧ mfderiv J M (C.orbitClass y) p u = w := by
  constructor
  · intro h
    let s := C.proj x
    let c := C.frame s
    let y := (C.product s x).2
    let a := -sectionForm D Ω s c v
    have he : C.orbitClass y (c.sec s) = x := (C.product s).left_inv (C.product_cover x)
    have hv := projection_velocity D s c v a
    have hu := (horizontal_iff D Ω s c v a).mpr rfl
    exact ⟨c.sec s,y,chartVelocity D s c v a,he,hv,hu,
      (C.horizontal_descent Ω _ _ _ _ hv hu).trans
        ((congrArg (fun z => C.horizontalLift Ω z v) he).trans h)⟩
  · rintro ⟨p,y,u,rfl,hv,hu,rfl⟩
    exact (C.horizontal_descent Ω p y v u hv hu).symm

theorem horizontal_linear (Ω : PrincipalConnection D) (x : C.Space) :
    ∃ l : S.model →L[ℝ] S.model × Y.model, ∀ v, l v = C.horizontalLift Ω x v := by
  let s := C.proj x
  let y := (C.product s x).2
  let T := (tau (localAction G Y y) 0).toContinuousLinearMap.restrictScalars ℝ
  let a := sectionForm D Ω s (C.frame s)
  let h := (ContinuousLinearMap.id ℝ S.model).prod (T.comp a)
  let e : (S.model × Y.model) ≃L[ℝ] (S.model × Y.model) :=
    (C.product_diff ℝ s).mfderiv (C.product_cover x)
  refine ⟨e.symm.toContinuousLinearMap.comp h,fun v => ?_⟩
  exact e.symm_apply_eq.mpr (C.velocity_lift Ω x v).symm

end Atlas
end NonlinearBKNMorphism.Subfibrations.Associated
