import ComplexFiberBundle.Geometry.HodgeVariation.OpenProjectiveFamily
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedIsotopyRigidity
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCurveBase

/-! Restrict a marked neighborhood to the open set on which the
comparison to the moving curve is defined. The forward and inverse
markings are restrictions of the original continuous family. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark.Shrink
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
    {A : SmoothProjectiveCurves f} {s : S}
    (N : MarkedNeighborhood A s) (W : Opens ↥N.domain) (hs : (⟨s,N.mem⟩ : ↥N.domain) ∈ W)


abbrev domain : Set S := Subtype.val '' (W : Set ↥N.domain)

include hs in
theorem mem : s ∈ domain N W := by
  exact ⟨⟨s,N.mem⟩,hs,rfl⟩

theorem sub : domain N W ⊆ N.domain := by
  rintro _ ⟨z,_,rfl⟩
  exact z.property

def lift (t : ↥(domain N W)) : ↥N.domain := ⟨t.val,sub N W t.property⟩

theorem lift_mem (t : ↥(domain N W)) : lift N W t ∈ W := by
  obtain ⟨z,h,e⟩ := t.property
  have he : lift N W t = z := Subtype.ext e.symm
  rw [he]
  exact h

def toW : ↥(domain N W) ≃ₜ ↥W where
  toFun t := ⟨lift N W t,lift_mem N W t⟩
  invFun z := ⟨z.val.val,⟨z.val,z.property,rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.subtype_mk (fun t => sub N W t.property)).subtype_mk (lift_mem N W)
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun z : ↥W => ⟨z.val,z.property,rfl⟩)

def liftTotal (y : {x : X // f x ∈ domain N W}) : {x : X // f x ∈ N.domain} :=
  ⟨y.val,sub N W y.property⟩

def restrictChart :
    (↥(domain N W) × CurveFiber f s) ≃ {x : X // f x ∈ domain N W} where
  toFun z := ⟨(N.marking.chart (lift N W z.1,z.2)).val,by
    rw [N.marking.over]
    exact z.1.property⟩
  invFun y := (⟨f y.val,y.property⟩,(N.marking.chart.symm (liftTotal N W y)).2)
  left_inv z := by
    apply Prod.ext
    · exact Subtype.ext (N.marking.over (lift N W z.1,z.2))
    · have h := congrArg Prod.snd (N.marking.chart.symm_apply_apply (lift N W z.1,z.2))
      exact h
  right_inv y := by
    let u := liftTotal N W y
    have he : (lift N W ⟨f y.val,y.property⟩,(N.marking.chart.symm u).2) =
        N.marking.chart.symm u := Prod.ext (Subtype.ext (N.marking.back u).symm) rfl
    have h := congrArg Subtype.val ((congrArg N.marking.chart he).trans
      (N.marking.chart.apply_symm_apply u))
    exact Subtype.ext h

abbrev restrictMark : MarkedNeighborhood A s where
  domain := domain N W
  isOpen := N.isOpen.isOpenMap_subtype_val _ W.isOpen
  mem := mem N W hs
  source := (sub N W).trans N.source
  marking := ⟨restrictChart N W,
    fun z => N.marking.over (lift N W z.1,z.2),
    fun _ => rfl,
    N.marking.forward.comp
      ((continuous_subtype_val.comp ((toW N W).continuous.comp continuous_fst)).prodMk continuous_snd),
    N.marking.inverse.comp (continuous_subtype_val.subtype_mk
      (fun y : {x : X // f x ∈ domain N W} => sub N W y.property))⟩

theorem fiber_eq (t : ↥(domain N W)) :
    (restrictMark N W hs).marking.fiber t = N.marking.fiber (toW N W t).val := by
  ext
  rfl

theorem homotopy [ChartedSpace Plane (CurveFiber f s)] {o : SurfaceOrientation (CurveFiber f s)}
    {Y : Type*} [TopologicalSpace Y] (t : ↥(domain N W))
    (m : CurveFiber f s ≃ₜ Y) (k : CurveFiber f t.val ≃ₜ Y)
    (hfix : ∀ x, N.marking.fiber ⟨s,N.mem⟩ x = x)
    (h : MarkedMaps.Respects o (N.marking.fiber (toW N W t).val) m k) :
    let R := restrictMark N W hs
    (⟨R.marking.between ⟨s,R.mem⟩ t,(R.marking.between ⟨s,R.mem⟩ t).continuous⟩ :
      C(CurveFiber f s,CurveFiber f t.val)).Homotopic
      ⟨m.trans k.symm,(m.trans k.symm).continuous⟩ := by
  intro R
  let g : C(Y,CurveFiber f t.val) := ⟨k.symm,k.symm.continuous⟩
  have e : (⟨R.marking.between ⟨s,R.mem⟩ t,(R.marking.between ⟨s,R.mem⟩ t).continuous⟩ :
      C(CurveFiber f s,CurveFiber f t.val)) = g.comp
      (⟨fun x => k (N.marking.fiber (toW N W t).val x),
        k.continuous.comp (N.marking.fiber (toW N W t).val).continuous⟩ : C(CurveFiber f s,Y)) := by
    apply ContinuousMap.ext
    intro x
    have he : (R.marking.fiber ⟨s,R.mem⟩).symm x = x :=
      (R.marking.fiber ⟨s,R.mem⟩).injective (by
        rw [Homeomorph.apply_symm_apply]
        exact (hfix x).symm)
    change R.marking.fiber t ((R.marking.fiber ⟨s,R.mem⟩).symm x) =
      k.symm (k (N.marking.fiber (toW N W t).val x))
    rw [he]
    exact (k.symm_apply_apply (N.marking.fiber (toW N W t).val x)).symm
  rw [e]
  exact (ContinuousMap.Homotopic.refl g).comp h.homotopic

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark.Shrink
end


/-! The reindexing homeomorphism identifies the two base charts and
their analytic plots. Relative holomorphy is preserved jointly in the
curve and parameter variables. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark.Shrink
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
    {A : SmoothProjectiveCurves f} {s : S}
    (N : MarkedNeighborhood A s) (W : Opens ↥N.domain) (hs : (⟨s,N.mem⟩ : ↥N.domain) ∈ W)


theorem open_plots (B : SmoothProjectiveCurves f) (hn : ∀ t, Nonempty (CurveFiber f t))
    {U : Set S} (oU : IsOpen U) (P : Parameter) (p : P.Pts → ↥U)
    (hp : (Common.base B).plots P (fun t => (p t).val)) :
    (Common.base (openFamily B hn U oU)).plots P p := by
  refine ⟨continuous_induced_rng.mpr hp.1,?_⟩
  intro x i h
  exact hp.2 x i.val h

theorem double_plots (hn : ∀ t, Nonempty (CurveFiber f t))
    (P : Parameter) (p : P.Pts → ↥W)
    (hp : (Common.base A).plots P (fun t => (p t).val.val)) :
    (Common.base (openFamily (openFamily A hn N.domain N.isOpen)
      (open_nonempty f hn N.domain) W W.isOpen)).plots P p :=
  open_plots (openFamily A hn N.domain N.isOpen) (open_nonempty f hn N.domain)
    W.isOpen P p (open_plots A hn N.isOpen P (fun t => (p t).val) hp)

section Transport
variable {U V B : Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace B]
    (e : U ≃ₜ V) (M : ComplexBase V)

def base : ComplexBase U where
  dim u := M.dim (e u)
  c u := e.transOpenPartialHomeomorph (M.c (e u))
  mem u := M.mem (e u)
  change i j x hx hj := by
    change e (e.symm ((M.c (e i)).symm x)) ∈ (M.c (e j)).source at hj
    rw [e.apply_symm_apply] at hj
    change DifferentiableAt ℂ (fun z =>
      M.c (e j) (e (e.symm ((M.c (e i)).symm z)))) x
    simp only [e.apply_symm_apply]
    exact M.change (e i) (e j) x hx hj

theorem rebase_hol {T : ComplexBase B} {φ : V → B} (h : ComplexBase.Hol M T φ) :
    ComplexBase.Hol (base e M) T (fun t => φ (e t)) := by
  refine ⟨h.1.comp e.continuous,?_⟩
  intro i j z hz hj
  change φ (e (e.symm ((M.c (e i)).symm z))) ∈ (T.c j).source at hj
  rw [e.apply_symm_apply] at hj
  change DifferentiableAt ℂ (fun w => T.c j (φ (e (e.symm ((M.c (e i)).symm w))))) z
  simp only [e.apply_symm_apply]
  exact h.2 (e i) j z hz hj

theorem rebase_plots (P : Parameter) (p : P.Pts → U)
    (h : M.plots P (fun t => e (p t))) : (base e M).plots P p := by
  refine ⟨?_,fun x j hj => h.2 x (e j) hj⟩
  simpa only [Function.comp_def,e.symm_apply_apply] using e.symm.continuous.comp h.1

theorem rebase_relative {Y : V → Type*} [∀ v, TopologicalSpace (Y v)]
    {κ : Type*} (c : ∀ v, κ → OpenPartialHomeomorph (Y v) ℂ)
    (h : RelativeCoordinates M c) : RelativeCoordinates (base e M) (fun u => c (e u)) := by
  have he : Continuous (fun p : U × ℂ => (e p.1,p.2)) :=
    (e.continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun u => h.1 (e u),fun i => (h.2.1 i).preimage he,
    fun i j => (h.2.2.1 i j).preimage he,?_⟩
  intro b i j z hz hi hj
  change z.2 ∈ (c (e (e.symm ((M.c (e b)).symm z.1))) i).target at hi
  change (c (e (e.symm ((M.c (e b)).symm z.1))) i).symm z.2 ∈
    (c (e (e.symm ((M.c (e b)).symm z.1))) j).source at hj
  change DifferentiableAt ℂ (fun w : Coord (M.dim (e b)) × ℂ =>
    c (e (e.symm ((M.c (e b)).symm w.1))) j
      ((c (e (e.symm ((M.c (e b)).symm w.1))) i).symm w.2)) z
  let d : Coord (M.dim (e b)) × ℂ := z
  have he' := e.apply_symm_apply ((M.c (e b)).symm d.1)
  have hi' : d.2 ∈ (c ((M.c (e b)).symm d.1) i).target :=
    (congrArg (fun v => d.2 ∈ (c v i).target) he').mp hi
  have hj' : (c ((M.c (e b)).symm d.1) i).symm d.2 ∈ (c ((M.c (e b)).symm d.1) j).source :=
    (congrArg (fun v => (c v i).symm d.2 ∈ (c v j).source) he').mp hj
  apply (h.2.2.2 (e b) i j d hz hi' hj').congr_of_eventuallyEq
  exact Eventually.of_forall fun w =>
    congrArg (fun v => c v j ((c v i).symm w.2)) (e.apply_symm_apply _)
end Transport

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark.Shrink
end
