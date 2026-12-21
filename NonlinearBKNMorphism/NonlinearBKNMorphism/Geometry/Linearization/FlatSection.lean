import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Abel

/-!
# Linearization of a real connection along a flat section

In an arbitrary product chart, the lift of a local field `v` has components
`(v, Γ v)`. We keep the base fields variable to retain the Lie bracket term.
All identities are local at `(x,u x)`. In particular, horizontality is imposed
only on the germ of the section at `x`, not on a whole vector space.
-/

noncomputable section
open Filter VectorField
open scoped Topology

namespace NonlinearBKNMorphism.Linearization.RealChart

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Fiber coordinate of the horizontal lift. -/
def lift (Γ : B × V → B →L[ℝ] V) (v : B → B) (p : B × V) := Γ p (v p.1)

/-- Vertical coordinate of the bracket of horizontal lifts minus the lift
of the base bracket, as in Proposition `prop:flat_pullback_flat`. -/
def curvature (Γ : B × V → B →L[ℝ] V) (v w : B → B) (p : B × V) :=
  fderiv ℝ (lift Γ w) p (v p.1, lift Γ v p) -
  fderiv ℝ (lift Γ v) p (w p.1, lift Γ w p) -
  lift Γ (lieBracket ℝ v w) p

/-- Linearization at a zero of a vertical field, computed within the fiber. -/
def linearize (F : B × V → V) (u : B → V) (x : B) : V →L[ℝ] V :=
  fderiv ℝ (fun z => F (x,z)) (u x)

/-- The horizontal bracket term of the vertical connection in product coordinates. -/
def horizontal (Γ : B × V → B →L[ℝ] V) (u : B → V) (v : B → B) (W : B → V)
    (x : B) :=
  fderiv ℝ W x (v x) - fderiv ℝ (lift Γ v) (x,u x) (0,W x)

/-- The full pullback using the Christoffel tensor `A` of any fiber connection. -/
def pullback (Γ : B × V → B →L[ℝ] V) (u : B → V)
    (A : B × V → V →L[ℝ] V →L[ℝ] V) (v : B → B) (W : B → V) (x : B) :=
  horizontal Γ u v W x + A (x,u x) (fderiv ℝ u x (v x) - lift Γ v (x,u x)) (W x)

/-- The convention for a linear connection is D², with the base bracket subtracted. -/
def pullbackCurvature (Γ : B × V → B →L[ℝ] V) (u : B → V)
    (A : B × V → V →L[ℝ] V →L[ℝ] V) (v w : B → B) (W : B → V) (x : B) :=
  pullback Γ u A v (pullback Γ u A w W) x -
    pullback Γ u A w (pullback Γ u A v W) x -
    pullback Γ u A (lieBracket ℝ v w) W x

variable {Γ : B × V → B →L[ℝ] V} {u W : B → V} {v w : B → B} {x : B}

lemma pullback_eq_horizontal (h : fderiv ℝ u x = Γ (x,u x))
    (A : B × V → V →L[ℝ] V →L[ℝ] V) (v : B → B) (W : B → V) :
    pullback Γ u A v W x = horizontal Γ u v W x := by
  simp [pullback, lift, h]

/-- Part one of Proposition `prop:flat_pullback_flat`. -/
theorem independent (h : fderiv ℝ u x = Γ (x,u x))
    (A A' : B × V → V →L[ℝ] V →L[ℝ] V) (v : B → B) (W : B → V) :
    pullback Γ u A v W x = pullback Γ u A' v W x := by
  rw [pullback_eq_horizontal h, pullback_eq_horizontal h]

private lemma smoothLift (hΓ : ContDiffAt ℝ 2 Γ (x,u x)) (hv : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (lift Γ v) (x,u x) :=
  hΓ.clm_apply (hv.comp _ contDiffAt_fst)

private lemma diffSecond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → V} {p : E} (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (fderiv ℝ f) p :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma graph_derivative (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (fun t => (t,u t)) ((ContinuousLinearMap.id ℝ B).prod (fderiv ℝ u x)) x :=
  (hasFDerivAt_id x).prodMk (hu.differentiableAt two_ne_zero).hasFDerivAt

private lemma along_lift (h : ∀ᶠ y in 𝓝 x, fderiv ℝ u y = Γ (y,u y))
    (hu : ContDiffAt ℝ 2 u x) (hΓ : ContDiffAt ℝ 2 Γ (x,u x))
    (hv : ContDiffAt ℝ 2 v x) (w : B → B) :
    fderiv ℝ (lift Γ v) (x,u x) (w x,lift Γ w (x,u x)) =
      fderiv ℝ u x (fderiv ℝ v x (w x)) +
        fderiv ℝ (fderiv ℝ u) x (w x) (v x) := by
  have heq : lift Γ v ∘ (fun t => (t,u t)) =ᶠ[𝓝 x] fun y => fderiv ℝ u y (v y) := by
    filter_upwards [h] with y hy
    simp [lift, hy]
  have d := ((smoothLift hΓ hv).differentiableAt two_ne_zero).hasFDerivAt.comp x
    (graph_derivative hu)
  have e := d.fderiv.symm.trans (heq.fderiv_eq.trans
    (fderiv_clm_apply (diffSecond hu) (hv.differentiableAt two_ne_zero)))
  change fderiv ℝ (lift Γ v) (x,u x) (w x, Γ (x,u x) (w x)) = _
  rw [← h.self_of_nhds]
  exact DFunLike.congr_fun e (w x)

/-- The curvature vanishes along a horizontal section even when it is
nonzero off the graph. -/
theorem curvature_on_section (h : ∀ᶠ y in 𝓝 x, fderiv ℝ u y = Γ (y,u y))
    (hu : ContDiffAt ℝ 2 u x) (hΓ : ContDiffAt ℝ 2 Γ (x,u x))
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
    curvature Γ v w (x,u x) = 0 := by
  have hs := hu.isSymmSndFDerivAt (by simp)
  unfold curvature
  rw [along_lift h hu hΓ hw, along_lift h hu hΓ hv, hs.eq (v x) (w x)]
  simp only [lift, lieBracket, ← h.self_of_nhds, map_sub]
  abel

private lemma d_horizontal (hu : ContDiffAt ℝ 2 u x)
    (h : fderiv ℝ u x = Γ (x,u x)) (hΓ : ContDiffAt ℝ 2 Γ (x,u x))
    (hw : ContDiffAt ℝ 2 w x) (hW : ContDiffAt ℝ 2 W x) (v : B → B) :
    fderiv ℝ (horizontal Γ u w W) x (v x) =
      (fderiv ℝ W x (fderiv ℝ w x (v x)) + fderiv ℝ (fderiv ℝ W) x (v x) (w x)) -
      (fderiv ℝ (lift Γ w) (x,u x) (0, fderiv ℝ W x (v x)) +
        fderiv ℝ (fderiv ℝ (lift Γ w)) (x,u x) (v x, lift Γ v (x,u x)) (0,W x)) := by
  have dl := (diffSecond (smoothLift hΓ hw)).hasFDerivAt.comp x (graph_derivative hu)
  have dW := (hasFDerivAt_const (𝕜 := ℝ) (0 : B) x).prodMk
    (hW.differentiableAt two_ne_zero).hasFDerivAt
  have d₁ := (diffSecond hW).hasFDerivAt.clm_apply (hw.differentiableAt two_ne_zero).hasFDerivAt
  have d₂ := dl.clm_apply dW
  have de := (d₁.fun_sub d₂).fderiv
  unfold horizontal
  refine (DFunLike.congr_fun de (v x)).trans ?_
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, Function.comp_apply, h, lift]

private lemma d_bracket_term (hΓ : ContDiffAt ℝ 2 Γ (x,u x))
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) (a : V) :
    fderiv ℝ (fun z => fderiv ℝ (lift Γ w) (x,z) (v x, lift Γ v (x,z))) (u x) a =
      fderiv ℝ (lift Γ w) (x,u x) (0, fderiv ℝ (lift Γ v) (x,u x) (0,a)) +
        fderiv ℝ (fderiv ℝ (lift Γ w)) (x,u x) (v x,lift Γ v (x,u x)) (0,a) := by
  have di := (hasFDerivAt_const (𝕜 := ℝ) x (u x)).prodMk (hasFDerivAt_id (u x))
  have dw := (diffSecond (smoothLift hΓ hw)).hasFDerivAt.comp (u x) di
  have dv := (hasFDerivAt_const (𝕜 := ℝ) (v x) (u x)).prodMk
    (((smoothLift hΓ hv).differentiableAt two_ne_zero).hasFDerivAt.comp (u x) di)
  refine (DFunLike.congr_fun (dw.clm_apply dv).fderiv a).trans ?_
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply, Function.comp_apply]
  rw [((smoothLift hΓ hw).isSymmSndFDerivAt (by simp)).eq (0,a)]

private lemma diff_bracket_term (hΓ : ContDiffAt ℝ 2 Γ (x,u x))
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
    DifferentiableAt ℝ (fun z => fderiv ℝ (lift Γ w) (x,z) (v x, lift Γ v (x,z))) (u x) := by
  have di := (hasFDerivAt_const (𝕜 := ℝ) x (u x)).prodMk (hasFDerivAt_id (u x))
  have dw := (diffSecond (smoothLift hΓ hw)).hasFDerivAt.comp (u x) di
  have dv := (hasFDerivAt_const (𝕜 := ℝ) (v x) (u x)).prodMk
    (((smoothLift hΓ hv).differentiableAt two_ne_zero).hasFDerivAt.comp (u x) di)
  exact (dw.clm_apply dv).differentiableAt

private lemma diff_lieBracket (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
    DifferentiableAt ℝ (lieBracket ℝ v w) x :=
  ((diffSecond hw).clm_apply (hv.differentiableAt two_ne_zero)).sub
    ((diffSecond hv).clm_apply (hw.differentiableAt two_ne_zero))

private lemma d_curvature (hΓ : ContDiffAt ℝ 2 Γ (x,u x))
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) (a : V) :
    linearize (curvature Γ v w) u x a =
      (fderiv ℝ (lift Γ w) (x,u x) (0, fderiv ℝ (lift Γ v) (x,u x) (0,a)) +
        fderiv ℝ (fderiv ℝ (lift Γ w)) (x,u x) (v x,lift Γ v (x,u x)) (0,a)) -
      (fderiv ℝ (lift Γ v) (x,u x) (0, fderiv ℝ (lift Γ w) (x,u x) (0,a)) +
        fderiv ℝ (fderiv ℝ (lift Γ v)) (x,u x) (w x,lift Γ w (x,u x)) (0,a)) -
      fderiv ℝ (lift Γ (lieBracket ℝ v w)) (x,u x) (0,a) := by
  have di := (hasFDerivAt_const (𝕜 := ℝ) x (u x)).prodMk (hasFDerivAt_id (u x))
  have hl : DifferentiableAt ℝ (lift Γ (lieBracket ℝ v w)) (x,u x) :=
    (hΓ.differentiableAt two_ne_zero).clm_apply
      ((diff_lieBracket hv hw).comp (x,u x) (f := Prod.fst) differentiableAt_fst)
  have dl := hl.hasFDerivAt.comp (u x) di
  have dh := (diff_bracket_term hΓ hv hw).hasFDerivAt.fun_sub
    (diff_bracket_term hΓ hw hv).hasFDerivAt
  unfold linearize curvature
  refine (DFunLike.congr_fun (dh.fun_sub dl).fderiv a).trans ?_
  simp only [sub_apply, d_bracket_term hΓ hv hw, d_bracket_term hΓ hw hv]
  rfl

private lemma pullback_second (h : ∀ᶠ y in 𝓝 x, fderiv ℝ u y = Γ (y,u y))
    (A : B × V → V →L[ℝ] V →L[ℝ] V) (v w : B → B) (W : B → V) :
    pullback Γ u A v (pullback Γ u A w W) x =
      horizontal Γ u v (horizontal Γ u w W) x := by
  have e : pullback Γ u A w W =ᶠ[𝓝 x] horizontal Γ u w W :=
    h.mono fun _ hy => pullback_eq_horizontal hy A w W
  rw [pullback_eq_horizontal h.self_of_nhds]
  unfold horizontal at *
  rw [e.fderiv_eq, e.eq_of_nhds]

/-- Proposition `prop:flat_pullback_flat`, curvature comparison for arbitrary
local fields. We differentiate the bracket in the fiber and use symmetry
of the Hessians of the lifts. No flatness of Γ is assumed. -/
theorem curvature_linearization (h : ∀ᶠ y in 𝓝 x, fderiv ℝ u y = Γ (y,u y))
    (hu : ContDiffAt ℝ 2 u x) (hΓ : ContDiffAt ℝ 2 Γ (x,u x))
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x)
    (hW : ContDiffAt ℝ 2 W x) (A : B × V → V →L[ℝ] V →L[ℝ] V) :
    pullbackCurvature Γ u A v w W x = -linearize (curvature Γ v w) u x (W x) := by
  have hs := hW.isSymmSndFDerivAt (by simp)
  rw [pullbackCurvature, pullback_second h, pullback_second h,
    pullback_eq_horizontal h.self_of_nhds, d_curvature hΓ hv hw]
  have e₁ := d_horizontal hu h.self_of_nhds hΓ hw hW v
  have e₂ := d_horizontal hu h.self_of_nhds hΓ hv hW w
  unfold horizontal at e₁ e₂ ⊢
  rw [e₁, e₂,
    hs.eq (v x) (w x)]
  simp only [lieBracket, map_sub, show ∀ a b : V, ((0 : B),a-b) = (0,a) - (0,b)
    from fun _ _ => by simp]
  abel

/-- If the ambient connection is flat, so is the pullback along a flat section. -/
theorem flat_pullback (h : ∀ᶠ y in 𝓝 x, fderiv ℝ u y = Γ (y,u y))
    (hu : ContDiffAt ℝ 2 u x) (hΓ : ContDiffAt ℝ 2 Γ (x,u x))
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x)
    (hW : ContDiffAt ℝ 2 W x) (hF : ∀ᶠ z in 𝓝 (u x), curvature Γ v w (x,z) = 0)
    (A : B × V → V →L[ℝ] V →L[ℝ] V) :
    pullbackCurvature Γ u A v w W x = 0 := by
  have hz : (fun z => curvature Γ v w (x,z)) =ᶠ[𝓝 (u x)] fun _ => (0 : V) := hF
  rw [curvature_linearization h hu hΓ hv hw hW, linearize, hz.fderiv_eq]
  simp

end NonlinearBKNMorphism.Linearization.RealChart
