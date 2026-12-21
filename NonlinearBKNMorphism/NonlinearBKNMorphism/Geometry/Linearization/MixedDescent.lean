import NonlinearBKNMorphism.Geometry.Linearization.HiggsWedge

/-!
# Descent of the mixed pseudo-curvature identity

The (1,0) lift need not be relatively holomorphic. On overlaps the
base argument of a contracted Higgs tensor changes holomorphically,
so it contributes no extra term to the (0,1) covariant derivative.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local instance mixedFinite : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance mixedBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

open NonlinearHodge.PaperGeometry
namespace ProductChart
variable (C C' : ProductChart P V)

/-- Matrix of the restriction on the product frame, extended arbitrarily
outside the chart. -/
private def restrictionMatrix (θ : AlmostHiggsField P) (u : SmoothSection B V P.f) (t : B) :
    B →L[ℂ] V := by
  classical
  exact if h : (t,C.localGraph u t) ∈ C.c.target then
    LinearMap.toContinuousLinearMap
      { toFun := fun a => C.higgsLocal θ a (t,C.localGraph u t)
        map_add' := fun a b => (C.higgs_linear θ h a b 1).1
        map_smul' := fun r b => (C.higgs_linear θ h 0 b r).2 }
    else 0

private theorem matrix_expression (θ : AlmostHiggsField P) (hs : s ∈ C.domain u) :
    ∀ᶠ t in 𝓝 (C.d s), ∀ a,
      C.restrictionMatrix θ u t a = C.higgsLocal θ a (t,C.localGraph u t) := by
  have h : ContinuousAt (fun t => (t,C.localGraph u t)) (C.d s) :=
    continuousAt_id.prodMk (C.graph_smooth hs).continuousAt
  filter_upwards [h.eventually (C.c.open_target.mem_nhds (C.in_target hs))] with t ht a
  change (t,C.localGraph u t) ∈ C.c.target at ht
  rw [restrictionMatrix,dite_eq_left ht]
  rfl

private theorem restriction_diff (θ : AlmostHiggsField P) (hs : s ∈ C.domain u) (a : B) :
    DifferentiableAt ℝ (fun t => C.higgsLocal θ a (t,C.localGraph u t)) (C.d s) := by
  have h := C.higgs_smooth θ (x := u.map s) hs a
  rw [← C.point_eq hs] at h
  exact (h.differentiableAt (by simp)).comp (C.d s) (f := fun t => (t,C.localGraph u t))
    (differentiableAt_id.prodMk ((C.graph_smooth hs).differentiableAt (by simp)))

private theorem matrix_diff (θ : AlmostHiggsField P) (hs : s ∈ C.domain u) :
    DifferentiableAt ℝ (fun t => (C.restrictionMatrix θ u t).restrictScalars ℝ) (C.d s) := by
  apply differentiableAt_of_columns
  intro a
  exact (C.restriction_diff θ hs a).congr_of_eventuallyEq
    ((C.matrix_expression θ hs).mono fun y hy => hy a)

private theorem overlap (N : FiberConnection P) (hs : s ∈ C.domain u)
    (hs' : s ∈ C'.domain u) :
    Change P u C.d C.d.symm C'.d.symm C.g C'.g C.c.symm C'.c.symm
      (C.baseTransition C') (C.transition C') (N.symbol C) (N.symbol C') (C.d s) := by
  apply C.change hs C' hs'
  have h₁ : C.point u s = C.c (u.map s) := C.point_eq hs
  have h₂ : (C'.d s,C.transition C' (C.c (u.map s))) = C'.c (u.map s) := by
    apply Prod.ext
    · change C'.d s = _
      rw [(C'.over _ hs').2,u.right]
    · change C'.g (C.c.symm (C.c (u.map s))) = _
      rw [C.c.left_inv hs]
  intro a b
  change fderiv ℝ (fderiv ℝ (C.transition C')) (C.point u s) (0,b) (0,a) +
      N.symbol C' (C'.d s,C.transition C' (C.point u s))
        (verticalD (C.transition C') (C.point u s) a)
        (verticalD (C.transition C') (C.point u s) b) =
    verticalD (C.transition C') (C.point u s) (N.symbol C (C.point u s) a b)
  rw [h₁,h₂,N.symbol_eq C' hs',N.symbol_eq C hs]
  exact N.transform C C' hs hs' a b

private theorem base_motion (N : FiberConnection P) (hs : s ∈ C.domain u)
    (hs' : s ∈ C'.domain u) :
    let τ := C.baseTransition C'
    ∀ᶠ t in 𝓝 (C.d s), ∀ a,
      baseD C'.d.symm (τ t) (fderiv ℂ τ t a) = baseD C.d.symm t a := by
  let τ := C.baseTransition C'
  have h := C.overlap C' N hs hs'
  have ht : τ (C.d s) = C'.d s := by
    unfold τ baseTransition
    rw [C.d.left_inv (C.in_base hs)]
  have hn := C'.d.open_target.eventually_mem (C'.d.map_source (C'.in_base hs'))
  rw [← ht] at hn
  filter_upwards [h.hol.eventually (by simp), h.hol.continuousAt.eventually hn,
      h.base.eventuallyEq_nhds] with y hy he heq a
  have hτ := (hy.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ
  have hd := heq.mfderiv_eq (I := IB) (I' := IB)
  rw [mfderiv_comp y ((C'.invBaseAt he).mdifferentiableAt (by simp))
    hτ.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hτ.fderiv] at hd
  exact DFunLike.congr_fun hd a

private theorem pullback_restriction (A : AlmostConnection P) (hD : Lifting D)
    (N : FiberConnection P) (θ : AlmostHiggsField P) (hs : s ∈ C.domain u)
    (hs' : s ∈ C'.domain u) (a b : B) :
    let t := C.d s
    let t' := C'.d s
    let R := fderiv ℂ (C.baseTransition C') t
    let T := C.higgsLocal θ a
    let T' := C'.higgsLocal θ (R a)
    pullbackD false (N.symbol C') (C'.field A D false (R b)) (C'.localGraph u)
      (R b) (fun y => T' (y,C'.localGraph u y)) t' =
    verticalD (C.transition C') (C.point u s) (pullbackD false (N.symbol C)
      (C.field A D false b) (C.localGraph u) b (fun y => T (y,C.localGraph u y)) t) := by
  let τ := C.baseTransition C'
  let K := C.transition C'
  let t := C.d s
  let f := C.localGraph u
  let f' := C'.localGraph u
  let R := fun y => (C'.restrictionMatrix θ u y).restrictScalars ℝ
  let σ := fun y => C.higgsLocal θ a (y,f y)
  have h := C.overlap C' N hs hs'
  have ht : C.baseTransition C' (C.d s) = C'.d s := by
    unfold baseTransition
    rw [C.d.left_inv (C.in_base hs)]
  have hb := C.base_motion C' N hs hs'
  have hv : ∀ᶠ y in 𝓝 (f t), FiberChange P C.d C.d.symm C.g C'.g K t y
      (C.c.symm (t,y)) ∧ C'.c.symm (τ t,K (t,y)) = C.c.symm (t,y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually h.change
  have hg : f' ∘ τ =ᶠ[𝓝 t] fun y => K (y,f y) := by
    filter_upwards [h.base,C.graph_near hs] with y he hn
    change C'.d.symm (τ y) = C.d.symm y at he
    have eq := C.point_inv hn.1
    unfold point at eq
    rw [hn.2] at eq
    change C'.g (u.map (C'.d.symm (τ y))) = C'.g (C.c.symm (y,C.localGraph u y))
    rw [he,eq]
  have h₁ := C'.field_relative (A := A) (D := D) hs' false hD (fderiv ℂ τ t b)
  have h₂ := C'.graph_smooth hs'
  have h₃ := C'.matrix_diff θ hs'
  have h₄ := C'.matrix_expression θ hs'
  unfold point at h₁
  rw [← ht] at h₁ h₂ h₃ h₄
  have hi : ∀ v, R (τ t) (Complex.I • v) =
      if true then Complex.I • R (τ t) v else -(Complex.I • R (τ t) v) := by
    intro v
    exact map_smul (C'.restrictionMatrix θ u (τ t)) _ _
  have he : (fun y => R (τ y) (fderiv ℂ τ y a)) =ᶠ[𝓝 t]
      fun y => fderiv ℝ K (y,f y) (0,σ y) := by
    have d : ContinuousAt (fun y => (y,f y)) t := continuousAt_id.prodMk
      (C.graph_smooth hs).continuousAt
    have ht' := C'.graph_near hs'
    rw [← ht] at ht'
    filter_upwards [d.eventually h.change,hb,h.hol.continuousAt.eventually h₄,hg,
      h.hol.continuousAt.eventually ht',
      d.eventually (C.c.open_target.mem_nhds (C.in_target hs))] with y hy he hR hf hn htarget
    have h₅ := hy.1
    have h₆ := hy.2
    change C'.c.symm (τ y,K (y,f y)) = C.c.symm (y,f y) at h₆
    change f' (τ y) = K (y,f y) at hf
    have htarget' : (τ y,f' (τ y)) ∈ C'.c.target := by
      have hv' := C'.in_target hn.1
      unfold point at hv'
      rw [hn.2] at hv'
      exact hv'
    change C'.restrictionMatrix θ u (τ y) (fderiv ℂ τ y a) =
      fderiv ℝ K (y,f y) (0,C.higgsLocal θ a (y,f y))
    rw [hR,C'.higgs_local_eq θ htarget',C.higgs_local_eq θ htarget,vertical_eq h₅.rel]
    dsimp only
    rw [hf,h₆,he]
    exact h₅.vertical _
  have h' := pullback_change_slot h.smooth (hv.mono fun _ hy => hy.1.rel)
    ((C.graph_smooth hs).differentiableAt (by simp)) (h₂.differentiableAt (by simp))
    h.hol hg (C.field_relative (A := A) (D := D) hs false hD b) h₁
    (FiberChange.related A D hv false b (hb.self_of_nhds b)) h.symbols
    (C.restriction_diff θ hs a) h₃ true a hi he
  simp only [Bool.false_eq_true,↓reduceIte,sub_zero] at h'
  rw [pullbackD_congr (σ := fun y => R y (fderiv ℂ τ t a))
    (τ := fun y => C'.higgsLocal θ (fderiv ℂ τ t a) (y,f' y))
    (h₄.mono fun _ hy => hy _)] at h'
  rw [ht] at h'
  exact h'

/-- In holomorphic-first ordering the pullback derivative has a
minus sign. This chart expression is independent of the chart. -/
def derivativeAt (D : QuotientDbar P) (N : FiberConnection P) (θ : AlmostHiggsField P)
    (hs : s ∈ C.domain u) (a b : B) : P.T10 (u.map s) :=
  let e := C.baseFrame (C.in_base hs)
  let T := C.higgsLocal θ (e a)
  let f := C.localGraph u
  let Γ := dbarCoefficient P D C.d.symm C.g C.c.symm (e b)
  (C.frame (x := u.map s) hs).symm
    (-pullbackD false (N.symbol C) Γ f (e b) (fun y => T (y,f y)) (C.d s))

theorem derivative_agrees (A : AlmostConnection P) (hD : Lifting D)
    (N : FiberConnection P) (θ : AlmostHiggsField P)
    (hs : s ∈ C.domain u) (hs' : s ∈ C'.domain u) (a b : B) :
    C.derivativeAt D N θ hs a b = C'.derivativeAt D N θ hs' a b := by
  let E := C.baseFrame (C.in_base hs)
  let E' := C'.baseFrame (C'.in_base hs')
  let R := fderiv ℂ (C.baseTransition C') (C.d s)
  have e (a : B) : R (E a) = E' a := by
    have hb := (C.base_motion C' N hs hs').self_of_nhds (E a)
    have he : C.baseTransition C' (C.d s) = C'.d s := by
      unfold baseTransition
      rw [C.d.left_inv (C.in_base hs)]
    rw [he] at hb
    change C'.argument (R (E a)) s = C.argument (E a) s at hb
    apply E'.symm.injective
    have h' (v : B) : E'.symm v = C'.argument v s := by
      have h := C'.argument_center (C'.in_base hs') (E'.symm v)
      rw [show C'.baseFrame (C'.in_base hs') (E'.symm v) = v from E'.apply_symm_apply v] at h
      exact h.symm
    rw [h',hb,LinearEquiv.symm_apply_apply]
    exact C.argument_center _ _
  have h := C.pullback_restriction C' A hD N θ hs hs' (E a) (E b)
  dsimp only at h
  have e' (a : B) : fderiv ℂ (C.baseTransition C') (C.d s) (E a) = E' a := e a
  rw [e',e'] at h
  apply (C'.frame (x := u.map s) hs').injective
  rw [C.frame_change C' hs hs',← C.point_eq hs]
  unfold derivativeAt
  dsimp only
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,map_neg]
  exact congrArg Neg.neg h.symm

def mixedAt (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (hs : s ∈ C.domain u) (a b : B) : P.T10 (u.map s) :=
  let e := C.baseFrame (C.in_base hs)
  let Γ := dbarCoefficient P D C.d.symm C.g C.c.symm (e b)
  (C.frame (x := u.map s) hs).symm
    (mixedPseudo Γ (C.higgsLocal θ (e a)) (C.point u s) (e b))

theorem mixed_intrinsic (D : QuotientDbar P) (N : FiberConnection P) (hθ : RelativeField θ)
    (hs : s ∈ C.domain u) (a b : B) :
    C.derivativeAt D N θ hs a b +
      N.linearized hθ (u.map s) a (Sections.dbar P u D s (baseBar b)) =
    C.mixedAt D θ hs a b := by
  let E := C.baseFrame (C.in_base hs)
  have h := C.mixed_section D hθ hs (N.symbol C) (E a) (E b)
  have he := N.jet_section hθ C hs (E a) (Sections.dbar P u D s (baseBar b))
  have e (a : B) : C.argument (E a) s = a := C.argument_center _ _
  dsimp only at h
  rw [e] at he h
  rw [← he] at h
  apply (C.frame (x := u.map s) hs).injective
  unfold derivativeAt mixedAt
  dsimp only
  rw [map_add,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact h

theorem mixed_agrees (A : AlmostConnection P) (hD : Lifting D)
    (N : FiberConnection P) (hθ : RelativeField θ)
    (hs : s ∈ C.domain u) (hs' : s ∈ C'.domain u) (a b : B) :
    C.mixedAt D θ hs a b = C'.mixedAt D θ hs' a b := by
  rw [← C.mixed_intrinsic D N hθ hs,← C'.mixed_intrinsic D N hθ hs',
    C.derivative_agrees C' A hD N θ hs hs']

end ProductChart
end NonlinearBKNMorphism.Linearization.Curved
