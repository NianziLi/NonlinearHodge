import ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriodNaturality
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter
universe u v w
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]


variable {f : X → S} {s t : S} {d n : ℕ}

/-- A product marking of the actual family over a neighborhood of s. -/
structure ProductMark (f : X → S) (s : S) where
  U : Set S
  openU : IsOpen U
  mem : s ∈ U
  F : (↥U × CurveFiber f s) ≃ {x : X // f x ∈ U}
  over : ∀ p, f (F p).val = p.1.val
  inv : ∀ y, (F.symm y).1.val = f y.val
  fixed : ∀ x, (F (⟨s,mem⟩,x)).val = x.val
  forward : Continuous F
  backward : Continuous F.symm

namespace ProductMark

variable (D : ProductMark f s)
def restricted (u : ↥D.U) (y : CurveFiber f u.val) : {x : X // f x ∈ D.U} :=
  ⟨y.val,by rw [y.property]; exact u.property⟩

def homeo (u : ↥D.U) : CurveFiber f s ≃ₜ CurveFiber f u.val where
  toFun x := ⟨(D.F (u,x)).val,D.over (u,x)⟩
  invFun y := (D.F.symm (D.restricted u y)).2
  left_inv x := by
    let w : {x : X // f x ∈ D.U} := D.F (u,x)
    change (D.F.symm w).2 = x
    exact congrArg Prod.snd (D.F.symm_apply_apply (u,x))
  right_inv y := by
    let w := D.restricted u y
    have he : (D.F.symm w).1 = u := Subtype.ext ((D.inv w).trans y.property)
    apply Subtype.ext
    change (D.F (u,(D.F.symm w).2)).val = w.val
    have eh : (u,(D.F.symm w).2) = D.F.symm w := Prod.ext he.symm rfl
    exact congrArg Subtype.val ((congrArg D.F eh).trans (D.F.apply_symm_apply w))
  continuous_toFun :=
    (continuous_subtype_val.comp (D.forward.comp (continuous_const.prodMk continuous_id))).subtype_mk _
  continuous_invFun := by
    have hr : Continuous (D.restricted u) :=
      (continuous_subtype_val : Continuous (fun y : CurveFiber f u.val => y.val)).subtype_mk _
    exact continuous_snd.comp (D.backward.comp hr)

def switchMap (B : ProductMark f t) (y : S) (hy : y ∈ D.U ∩ B.U) :
    CurveFiber f s ≃ₜ CurveFiber f t :=
  (D.homeo ⟨y,hy.1⟩).trans (B.homeo ⟨y,hy.2⟩).symm

theorem change_cont (B : ProductMark f t) :
    Continuous (fun q : ↥(D.U ∩ B.U) × CurveFiber f s =>
      D.switchMap B q.1.val q.1.property q.2) := by
  let u := fun q : ↥(D.U ∩ B.U) × CurveFiber f s =>
    (⟨q.1.val,q.1.property.1⟩ : D.U)
  let x := fun q : ↥(D.U ∩ B.U) × CurveFiber f s => (D.F (u q,q.2)).val
  have hu : Continuous u := (continuous_subtype_val.comp continuous_fst).subtype_mk _
  have hx : Continuous x := continuous_subtype_val.comp (D.forward.comp (hu.prodMk continuous_snd))
  have hx' (q : ↥(D.U ∩ B.U) × CurveFiber f s) : f (x q) ∈ B.U := by
    unfold x
    rw [D.over]
    exact q.1.property.2
  exact continuous_snd.comp (B.backward.comp (hx.subtype_mk hx'))

/-- The changes of topological marking induce locally constant integral
matrices, by homotopy invariance on singular one-cycles. -/
theorem change_homotopy (B : ProductMark f t) (y z : ↥(D.U ∩ B.U)) (p : Path y z) :
    marked (D.switchMap B y.val y.property) = marked (D.switchMap B z.val z.property) := by
  let H : C(I × CurveFiber f s,CurveFiber f t) :=
    ⟨fun q => D.switchMap B (p q.1).val (p q.1).property q.2,
      (D.change_cont B).comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have h := homotopy (cm (D.switchMap B y.val y.property))
      (cm (D.switchMap B z.val z.property)) H
      (by intro x; change (fun w : ↥(D.U ∩ B.U) => D.switchMap B w.val w.property x) (p 0) = _
          rw [p.source];rfl)
      (by intro x; change (fun w : ↥(D.U ∩ B.U) => D.switchMap B w.val w.property x) (p 1) = _
          rw [p.target];rfl)
  exact AddEquiv.ext fun _ => DFunLike.congr_fun h _

end ProductMark

theorem product_marking (family : SmoothProjectiveCurves f) (g : ℕ) (hg : 2 ≤ g)
    (hgen : ∀ s, HasGenus (CurveFiber f s) g) (s : S) :
    Nonempty (ProductMark f s) := by
  let P := family.localChart s
  obtain ⟨r,_,_,ho,hs,T,F,hf,h0,hj,hi,hk⟩ :=
    smoothRadialCurveTrivialization f family g hg hgen s
  let U := P.neighborhood r
  let A := ↥U × CurveFiber f s
  let B := {x : X // f x ∈ U}
  have hc : Continuous (fun p : A => P.e p.1.val) :=
    P.e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
      (fun p => p.1.property.1)
  have hJ : Continuous (fun p : A => P.j p.2.val) :=
    (FiberChart.jc P).comp continuous_snd
  have hf0 : Continuous (fun p : A => P.j (F p).val) := by
    have he : (fun p : A => P.j (F p).val) = (fun p => T.F (P.e p.1.val, P.j p.2.val)) :=
      funext hj
    rw [he]
    apply T.smooth.continuousOn.comp_continuous (hc.prodMk hJ)
    intro p
    refine ⟨p.1.property.2,?_⟩
    have hh := FiberChart.image P p.2
    rw [P.center] at hh
    exact hh
  have cf : Continuous F := by
    have he : Continuous (fun p : A => P.decode (P.e p.1.val,P.j (F p).val)) := by
      apply P.continuous_decode.comp_continuous (hc.prodMk hf0)
      intro p
      exact ⟨(F p).val, (F p).property.1,congrArg P.e (hf p),rfl⟩
    have h : (fun p : A => P.decode (P.e p.1.val,P.j (F p).val)) =
        (fun p => (F p).val) := by
      funext p
      rw [←hf p,P.recover _ (F p).property.1]
    rw [h] at he
    exact he.subtype_mk _
  have cf0 : Continuous (fun y : B => f y.val) := family.continuous.comp continuous_subtype_val
  have ce : Continuous (fun y : B => P.e (f y.val)) :=
    P.e.continuousOn.comp_continuous cf0 (fun y => y.property.1)
  have cj : Continuous (fun y : B => P.j y.val) :=
    P.continuous_j.comp_continuous continuous_subtype_val (fun y => y.property.1)
  have cg0 : Continuous (fun y : B => P.j (F.symm y).2.val) := by
    have he : (fun y : B => P.j (F.symm y).2.val) =
        (fun y => T.G (P.e (f y.val),P.j y.val)) := funext hk
    rw [he]
    apply T.inverseSmooth.continuousOn.comp_continuous (ce.prodMk cj)
    intro y
    exact ⟨y.property.2, y.val,y.property.1,rfl,rfl⟩
  have cg : Continuous F.symm := by
    have h₁ : Continuous (fun y : B => (F.symm y).1.val) := by
      rw [show (fun y : B => (F.symm y).1.val) = (fun y => f y.val) from funext hi]
      exact cf0
    have h₂ : Continuous (fun y : B => P.decode (P.e s,P.j (F.symm y).2.val)) :=
      P.continuous_decode.comp_continuous (continuous_const.prodMk cg0)
        (fun y => FiberChart.image P (F.symm y).2)
    have he : (fun y : B => P.decode (P.e s,P.j (F.symm y).2.val)) =
        (fun y => (F.symm y).2.val) := funext fun y => FiberChart.recovered P _
    rw [he] at h₂
    exact (h₁.subtype_mk _).prodMk (h₂.subtype_mk _)
  exact ⟨⟨U,ho,hs,F,hf,hi,h0,cf,cg⟩⟩
theorem small_paths (family : SmoothProjectiveCurves f) (A : Set S) (hA : IsOpen A)
    (y : S) (hy : y ∈ A) :
    ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ A, Nonempty (Path (⟨z,hz⟩ : A) ⟨y,hy⟩) := by
  let P := family.localChart y
  let V := P.e.target ∩ P.e.symm ⁻¹' (A)
  have hV : V ∈ 𝓝 (P.e y) := by
    have hm := P.e.map_source P.mem
    refine inter_mem (P.e.open_target.mem_nhds hm) ?_
    apply (P.e.symm.continuousAt hm)
    apply hA.mem_nhds
    rw [P.e.left_inv P.mem]
    exact hy
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [P.e.open_source.mem_nhds P.mem,
    (P.e.continuousAt P.mem).eventually (Metric.isOpen_ball.eventually_mem
      (Metric.mem_ball_self hr : P.e y ∈ Metric.ball (P.e y) r))] with z hz' hz''
  intro hz
  have pc := (convex_ball (P.e y) r).isPathConnected ⟨P.e y,Metric.mem_ball_self hr⟩
  obtain ⟨q,hq⟩ := pc.joinedIn _ hz'' _ (Metric.mem_ball_self hr)
  have hc : Continuous (fun u => P.e.symm (q u)) :=
    P.e.symm.continuousOn.comp_continuous q.continuous (fun u => (hrV (hq u)).1)
  let p : Path (⟨z,hz⟩ : ↥(A)) ⟨y,hy⟩ := {
    toFun := fun u => ⟨P.e.symm (q u),(hrV (hq u)).2⟩
    continuous_toFun := hc.subtype_mk _
    source' := Subtype.ext ((congrArg P.e.symm q.source).trans (P.e.left_inv hz'))
    target' := Subtype.ext ((congrArg P.e.symm q.target).trans (P.e.left_inv P.mem)) }
  exact ⟨p⟩

/-- Relative versions of the integral marking transformations. -/
theorem locally_fixed (family : SmoothProjectiveCurves f)
    (D : ProductMark f s) (B : ProductMark f t)
    (y : S) (hy : y ∈ D.U ∩ B.U) :
    ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ D.U ∩ B.U, marked (D.switchMap B z hz) =
      marked (D.switchMap B y hy) := by
  filter_upwards [small_paths family _ (D.openU.inter B.openU) y hy] with z hz
  intro h
  obtain ⟨p⟩ := hz h
  exact D.change_homotopy B ⟨z,h⟩ ⟨y,hy⟩ p

end

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
