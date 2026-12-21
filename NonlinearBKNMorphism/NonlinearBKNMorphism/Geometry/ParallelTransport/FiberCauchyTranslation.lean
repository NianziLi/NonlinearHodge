import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberPrimitiveBound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Cauchy–Green integration along constant complex directions

The integration coordinates are translations of the evaluation point.
They permit unrestricted real-smooth parameters and fixed-coordinate
cutoffs. The commutation identity holds also in the integrated direction.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
open NonlinearHodge.PaperGeometry.CauchyGreen
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NzLean.HolomorphicConnections.FiberHomotopy



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [ProperSpace E] {f g : E → ℂ} {e v x : E} {R : ℝ}

def bar (v : E) (f : E → ℂ) (x : E) : ℂ := dbar f x v

omit [ProperSpace E] in
theorem smooth_bar (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (bar v f) := by
  have hu := (contDiff_infty_iff_fderiv.mp hf).2
  have h (w : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ f x w) :=
    hu.clm_apply contDiff_const
  exact contDiff_const.mul ((h v).add (contDiff_const.mul (h (I • v))))

omit [ProperSpace E] in
theorem bar_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v x : E) :
    bar v (fun z => f z - g z) x = bar v f x - bar v g x := by
  unfold bar dbar
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [antiPart_apply,sub_apply,smul_eq_mul]
  ring

omit [ProperSpace E] in
theorem bar_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v x : E) :
    bar v (fun z => f z * g z) x = bar v f x * g x + f x * bar v g x := by
  unfold bar dbar
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [antiPart_apply,add_apply,smul_apply,smul_eq_mul]
  ring

omit [ProperSpace E] in
theorem bar_commute (hf : ContDiff ℝ ∞ f) (u v x : E) :
    bar u (bar v f) x = bar v (bar u f) x := by
  exact sub_eq_zero.mp (dbarOne_dbar (hf.contDiffAt.of_le (by simp)) u v)

def T (R : ℝ) (e : E) (f : E → ℂ) (x : E) : ℂ :=
  parameterPrimitive (fun p : E × ℂ => f (p.1 + p.2 • e)) R (x,0)

omit [ProperSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem T_translate (R : ℝ) (f : E → ℂ) (e x : E) (z : ℂ) :
    T R e f (x + z • e) = primitive (fun w => f (x + w • e)) R z := by
  let dir (θ : ℝ) := Complex.exp (θ * I)
  change (-(Real.pi : ℂ)⁻¹ * ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (dir θ) * f (x + z • e + circleMap 0 r θ • e)) =
    -(Real.pi : ℂ)⁻¹ * ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (dir θ) * f (x + circleMap z r θ • e)
  simp only [circleMap,zero_add,add_smul,add_assoc]

omit [ProperSpace E] in
private theorem smoothFamily (hf : ContDiff ℝ ∞ f) (e : E) :
    ContDiff ℝ ∞ (fun p : E × ℂ => f (p.1 + p.2 • e)) :=
  hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))

theorem smooth_T (hf : ContDiff ℝ ∞ f) (R : ℝ) (e : E) :
    ContDiff ℝ ∞ (T R e f) :=
by
  let F (p : E × ℂ) := f (p.1 + p.2 • e)
  let a (y : E) := (y, (0:ℂ))
  have h : ContDiff ℝ ∞ (parameterPrimitive F R) :=
    smooth_parameterPrimitive (smoothFamily hf e) R
  have ha : ContDiff ℝ ∞ a := contDiff_id.prodMk contDiff_const
  exact ContDiff.comp (f := a) (g := parameterPrimitive F R) h ha

theorem bar_T (hf : ContDiff ℝ ∞ f) (R : ℝ) (e v x : E) :
    bar v (T R e f) x = T R e (bar v f) x := by
  let F := fun p : E × ℂ => f (p.1 + p.2 • e)
  have hF : ContDiff ℝ ∞ F := smoothFamily hf e
  have h := smooth_parameterPrimitive hF R
  unfold bar
  change dbar (fun y => parameterPrimitive F R (y,0)) x v = _
  rw [dbar_baseSlice (h.differentiable (by simp) _),dbar_parameterPrimitive_base hF]
  have eq (w : ℂ) : dbar (fun y => F (y,w)) x v = dbar f (x+w • e) v := by
    have hd : HasFDerivAt (fun y => y + w • e) (ContinuousLinearMap.id ℂ E) x :=
      (hasFDerivAt_id x).add_const _
    have hc := dbar_comp_holomorphic (f := f) (g := fun y => y + w • e)
      (hf.differentiable (by simp) _) hd.differentiableAt v
    rw [hd.fderiv] at hc
    exact hc
  exact congrArg (fun g => primitive g R 0) (funext eq)

theorem bar_T_self (hf : ContDiff ℝ ∞ f) (hr : 0 ≤ R)
    (hx : ∀ z : ℂ, ‖z‖ = R → f (x + z • e) = 0) :
    bar e (T R e f) x = f x := by
  let l (z : ℂ) := x + z • e
  have hl : HasFDerivAt l ((ContinuousLinearMap.id ℂ ℂ).smulRight e) 0 :=
    ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const e).const_add x
  have eq := dbar_comp_holomorphic (f := T R e f) (g := l)
    ((smooth_T hf R e).differentiable (by simp) _) hl.differentiableAt 1
  have el : l 0 = x := by simp [l]
  have ed : fderiv ℂ l 0 1 = e := by rw [hl.fderiv]; simp
  have ef : T R e f ∘ l = primitive (f ∘ l) R := funext (T_translate R f e x)
  rw [el,ed,ef] at eq
  have sm : ContDiff ℝ ∞ (f ∘ l) :=
    (smoothFamily hf e).comp (contDiff_const.prodMk contDiff_id)
  have bd : ∀ θ, (f ∘ l) (circleMap 0 R θ) = 0 := by
    intro θ
    exact hx _ (by simpa only [dist_zero_right] using
      (show dist (circleMap 0 R θ) 0 = R from circleMap_mem_sphere 0 hr θ))
  exact eq.symm.trans ((dbar_primitive sm 0 hr bd).trans (congrArg f el))

section Integral
omit [ProperSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
theorem T_congr (h : ∀ z : ℂ, f (x + z • e) = g (x + z • e)) :
    T R e f x = T R e g x := by
  change primitive (fun w => f (x + w • e)) R 0 =
    primitive (fun w => g (x + w • e)) R 0
  exact congrArg (fun u => primitive u R 0) (funext h)

private theorem slice_cont (hf : Continuous f) (x e : E) :
    Continuous (fun w : ℂ => f (x + w • e)) :=
  hf.comp (continuous_const.add (continuous_id.smul continuous_const))

theorem T_add (hf : Continuous f) (hg : Continuous g) (R : ℝ) (e x : E) :
    T R e (fun y => f y + g y) x = T R e f x + T R e g x :=
  primitive_add (slice_cont hf x e) (slice_cont hg x e) R 0

theorem T_sub (hf : Continuous f) (hg : Continuous g) (R : ℝ) (e x : E) :
    T R e (fun y => f y - g y) x = T R e f x - T R e g x :=
  primitive_sub (slice_cont hf x e) (slice_cont hg x e) R 0

theorem T_smul (k : ℂ) (R : ℝ) (e x : E) :
    T R e (fun y => k • f y) x = k • T R e f x :=
  primitive_smul (f := fun z => f (x + z • e)) k R 0

theorem T_norm {M : ℝ} (hr : 0 ≤ R)
    (h : ∀ z : ℂ, ‖f (x + z • e)‖ ≤ M) :
    ‖T R e f x‖ ≤ 2 * R * M :=
  primitive_norm (f := fun z => f (x + z • e)) (z := 0) hr (fun w _ => h w)

end Integral

structure Box (ι E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  axis : ι → E
  proj : ι → E →L[ℂ] ℂ
  own : ∀ i, proj i (axis i) = 1
  other : ∀ i j, i ≠ j → proj i (axis j) = 0

structure Cut (r b L : ℝ) where
  χ : ℂ → ℂ
  smooth : ContDiff ℝ ∞ χ
  bound : ∀ z, ‖χ z‖ ≤ 1
  one : ∀ z, ‖z‖ ≤ r → χ z = 1
  zero : ∀ z, b ≤ ‖z‖ → χ z = 0
  d : ∀ z, ‖bar 1 χ z‖ ≤ L
  small : 0 < r
  gap : r < b
  nonneg : 0 ≤ L

variable {ι : Type} {r b L : ℝ}
  (B : Box ι E) (c : Cut r b L)

def mask (i : ι) (x : E) : ℂ := c.χ (B.proj i x)

omit [ProperSpace E] in
theorem mask_smooth (i : ι) : ContDiff ℝ ∞ (mask B c i) :=
  c.smooth.comp ((B.proj i).contDiff.restrict_scalars ℝ)

omit [ProperSpace E] in
theorem bar_mask (i j : ι) (x : E) :
    bar (B.axis j) (mask B c i) x = bar (B.proj i (B.axis j)) c.χ (B.proj i x) := by
  have eq := dbar_comp_holomorphic (f := c.χ) (g := B.proj i) (x := x)
    (c.smooth.differentiable (by simp) _) (B.proj i).differentiableAt (B.axis j)
  rw [(B.proj i).hasFDerivAt.fderiv] at eq
  exact eq

omit [ProperSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem mask_outer {i : ι} {x : E} (hx : ‖B.proj i x‖ ≤ r)
    (z : ℂ) (hz : ‖z‖ = b + r) : mask B c i (x + z • B.axis i) = 0 := by
  unfold mask
  rw [map_add,map_smul,B.own,smul_eq_mul,mul_one]
  apply c.zero
  have l := norm_sub_le (B.proj i x + z) (B.proj i x)
  rw [add_sub_cancel_left,hz] at l
  linarith

omit [ProperSpace E] in
theorem mask_off {i : ι} {x : E} (hx : b < ‖B.proj i x‖) :
    mask B c i x = 0 ∧ bar (B.axis i) (mask B c i) x = 0 := by
  refine ⟨c.zero _ hx.le,?_⟩
  have eq : mask B c i =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(B.proj i).continuous.continuousAt.norm.eventually
      (lt_mem_nhds hx)] with y hy
    exact c.zero _ (le_of_lt hy)
  rw [bar,dbar_congr_germ eq,dbar_eq_zero_of_differentiableAt (differentiableAt_const _)]
  rfl

def residual (a : ι → E → ℂ) (u : E → ℂ) (i : ι) (x : E) :=
  a i x - bar (B.axis i) u x

def curl (a : ι → E → ℂ) (i j : ι) (x : E) :=
  bar (B.axis i) (a j) x - bar (B.axis j) (a i) x

def improve (i : ι) (a : ι → E → ℂ) (u : E → ℂ) : E → ℂ :=
  u + T (b+r) (B.axis i) (fun y => mask B c i y * residual B a u i y)

def potential (a : ι → E → ℂ) : List ι → E → ℂ
  | [] => fun _ => 0
  | i :: l => improve B c i a (potential a l)

variable (a : ι → E → ℂ)

omit [ProperSpace E] in
theorem smooth_residual {u : E → ℂ} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hu : ContDiff ℝ ∞ u) (i : ι) : ContDiff ℝ ∞ (residual B a u i) :=
  (ha i).sub (smooth_bar hu _)

theorem smooth_improve {u : E → ℂ} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hu : ContDiff ℝ ∞ u) (i : ι) : ContDiff ℝ ∞ (improve B c i a u) :=
  hu.add (smooth_T ((mask_smooth B c i).mul (smooth_residual B a ha hu i)) _ _)

theorem smooth_potential (ha : ∀ j, ContDiff ℝ ∞ (a j)) (l : List ι) :
    ContDiff ℝ ∞ (potential B c a l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih => exact smooth_improve B c a ha ih i

omit [ProperSpace E] in
theorem curl_residual {u : E → ℂ} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hu : ContDiff ℝ ∞ u) (i j : ι) (x : E) :
    curl B (residual B a u) i j x = curl B a i j x := by
  unfold curl residual
  rw [bar_sub (ha j) (smooth_bar hu _),bar_sub (ha i) (smooth_bar hu _),bar_commute hu]
  abel

theorem residual_self {u : E → ℂ} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hu : ContDiff ℝ ∞ u) (i : ι) (hx : ‖B.proj i x‖ ≤ r) :
    residual B a (improve B c i a u) i x = 0 := by
  let F := fun y => mask B c i y * residual B a u i y
  have sm := (mask_smooth B c i).mul (smooth_residual B a ha hu i)
  have hr := add_nonneg (c.small.le.trans c.gap.le) c.small.le
  have he : bar (B.axis i) (T (b+r) (B.axis i) F) x = F x :=
    bar_T_self sm hr (fun z hz => by simp only [F,mask_outer B c hx z hz,zero_mul])
  change a i x - dbar (u + T (b+r) (B.axis i) F) x (B.axis i) = 0
  rw [dbar_add (hu.differentiable (by simp) x)
    ((smooth_T sm _ _).differentiable (by simp) x)]
  unfold bar at he
  rw [he]
  simp only [F,mask,c.one _ hx,one_mul,residual,bar]
  abel

def propagated (i : ι) (v h : E → ℂ) (x : E) :=
  bar (B.axis i) (mask B c i) x * v x + mask B c i x * h x

theorem residual_next {u : E → ℂ} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hu : ContDiff ℝ ∞ u) {i j : ι} (hne : i ≠ j) (hx : ‖B.proj i x‖ ≤ r) :
    residual B a (improve B c i a u) j x =
      T (b+r) (B.axis i) (propagated B c i (residual B a u j) (curl B a i j)) x := by
  let F (k : ι) := fun y => mask B c i y * residual B a u k y
  have sm (k : ι) : ContDiff ℝ ∞ (F k) :=
    (mask_smooth B c i).mul (smooth_residual B a ha hu k)
  have hr := add_nonneg (c.small.le.trans c.gap.le) c.small.le
  have he : T (b+r) (B.axis i) (bar (B.axis i) (F j)) x = residual B a u j x := by
    rw [← bar_T (sm j),bar_T_self (sm j) hr]
    · simp only [F,mask,c.one _ hx,one_mul]
    · intro z hz
      simp only [F,mask_outer B c hx z hz,zero_mul]
  have key (y : E) : bar (B.axis i) (F j) y - bar (B.axis j) (F i) y =
      propagated B c i (residual B a u j) (curl B a i j) y := by
    unfold F propagated
    rw [bar_mul (mask_smooth B c i) (smooth_residual B a ha hu j),
      bar_mul (mask_smooth B c i) (smooth_residual B a ha hu i),
      bar_mask B c i j,B.other i j hne,← curl_residual B a ha hu i j y]
    have hz : bar 0 c.χ (B.proj i y) = 0 := map_zero _
    rw [hz,curl]
    ring
  change a j x - dbar (u + T (b+r) (B.axis i) (F i)) x (B.axis j) = _
  rw [dbar_add (hu.differentiable (by simp) x)
    ((smooth_T (sm i) _ _).differentiable (by simp) x), ← sub_sub]
  change residual B a u j x - bar (B.axis j) (T (b+r) (B.axis i) (F i)) x = _
  rw [← he,bar_T (sm i), ← T_sub (smooth_bar (sm j) _).continuous
    (smooth_bar (sm i) _).continuous]
  exact T_congr (fun _ => key _)

end NzLean.HolomorphicConnections.FiberHomotopy
end
