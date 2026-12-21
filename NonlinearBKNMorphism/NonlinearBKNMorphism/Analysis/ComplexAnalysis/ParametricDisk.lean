import NonlinearBKNMorphism.Analysis.ComplexAnalysis.ParametricCoefficient
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CircleRegularity

/-! # Parameter-dependent solutions on the unit disk -/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault
open Filter Set Metric Topology
open scoped BoundedContinuousFunction ContDiff
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B]

namespace ParametricBar
variable {A : E → B →L[ℂ] B} (hA : ContDiff ℝ ∞ A) (v : E) (b : B)

/-- A small coefficient gives a resolvent at each translation. -/
def Good (hA : ContDiff ℝ ∞ A) (v p : E) (r : ℝ) : Prop :=
  ∀ h : ℂ, UnitCoefficient (circleInverse B) (coeff hA v (h,p,r))

theorem good_near (x : E) :
    ∀ᶠ q : E × ℝ in 𝓝 (x,0), Good hA v q.1 q.2 := by
  have hc : Continuous (fun q : E × ℝ => coeff hA v (0,q.1,q.2)) :=
    (coeff_smooth hA v).continuous.comp (by fun_prop)
  have ht : Tendsto (fun q : E × ℝ => coeff hA v (0,q.1,q.2)) (𝓝 (x,0)) (𝓝 0) := by
    simpa only [coeff_zero] using hc.continuousAt (x := (x,0)).tendsto
  filter_upwards [ht.eventually (eventually_unitCoefficient_translate (circleInverse B))]
    with q hq h
  rw [coeff_translate]
  exact hq h

/-- Evaluation at zero after translating the coefficient by the disk coordinate.
This presentation provides smoothness in the disk coordinate as well as the parameters. -/
def sol (hA : ContDiff ℝ ∞ A) (v : E) (b : B) (q : ℂ × E × ℝ) : B :=
  U (circleInverse B) b (coeff hA v q) 0

omit [FiniteDimensional ℝ E] in
@[simp] theorem sol_zero (z : ℂ) (p : E) : sol hA v b (z,p,0) = b := by
  rw [sol, coeff_zero, U_zero]
  rfl

theorem sol_smooth {q : ℂ × E × ℝ} (hg : Good hA v q.2.1 q.2.2) :
    ContDiffAt ℝ ∞ (sol hA v b) q := by
  let L : (ℂ →ᵇ B) →L[ℝ] B := BoundedContinuousFunction.evalCLM ℝ 0
  have he : ContDiff ℝ ∞ L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℂ →ᵇ B) (F := B) L
  have hu := (U_smooth (circleInverse B) b (hg q.1)).restrict_scalars ℝ
  exact he.contDiffAt.comp q (hu.comp q (coeff_smooth hA v).contDiffAt)

omit [FiniteDimensional ℝ E] in
theorem sol_eq {p : E} {r : ℝ} (hg : Good hA v p r) :
    (fun z => sol hA v b (z,p,r)) = ⇑(U (circleInverse B) b (coeff hA v (0,p,r))) := by
  funext z
  have hs : UnitCoefficient (circleInverse B) (translateBounded z (coeff hA v (0,p,r))) := by
    rw [← coeff_translate]
    exact hg z
  rw [sol, coeff_translate, U_translate _ _ _ (circleInverse_translate z) (hg 0) hs, zero_add]

/-- Directions in which the coefficient is holomorphic throughout the rescaled disk
remain holomorphic for the solution. -/
theorem sol_bar_param {p : E} {r : ℝ} (hg : Good hA v p r) (z : ℂ) (w : E)
    (hw : ∀ t ∈ closedBall (0 : ℂ) 2, barD A (p + r • t • v) w = 0) :
    barD (fun y => sol hA v b (z,y,r)) p w = 0 := by
  let a := fun y => coeff hA v (z,y,r)
  have ha : ContDiff ℝ ∞ a := (coeff_smooth hA v).comp (by fun_prop)
  let g := U (circleInverse B) b
  have hu : DifferentiableAt ℂ g (a p) := (U_smooth _ b (hg z)).differentiableAt (by simp)
  have hgf : DifferentiableAt ℝ (g ∘ a) p :=
    (((U_smooth _ b (hg z)).restrict_scalars ℝ).comp p ha.contDiffAt).differentiableAt (by simp)
  have hbar : barD a p w = 0 := coeff_bar hA v (z,p,r) w hw
  change barD (fun y => (g ∘ a) y 0) p w = 0
  rw [← barD_eval (f := g ∘ a) hgf, barD_holomorphic_comp (g := g) (f := a) hu (ha.differentiable (by simp) p),
    hbar, map_zero (fderiv ℂ g (a p))]
  rfl

private theorem smooth_eval (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] :
    ContDiff ℝ ∞ (fun q : (B →L[ℂ] B) × B => q.1 q.2) := by
  have h : ContDiff ℂ ∞ (fun q : (B →L[ℂ] B) × B => q.1 q.2) :=
    contDiff_fst.clm_apply contDiff_snd
  exact h.restrict_scalars ℝ

/-- On the unit disk the solution obeys the rescaled equation. -/
theorem sol_bar_disk {p : E} {r : ℝ} (hg : Good hA v p r) {z : ℂ} (hz : ‖z‖ < 1) :
    barD (fun t => sol hA v b (t,p,r)) z 1 =
      r • A (p + r • z • v) (sol hA v b (z,p,r)) := by
  let a := coeff hA v (0,p,r)
  let u := U (circleInverse B) b a
  have he : (fun t => sol hA v b (t,p,r)) = ⇑u := sol_eq hA v b hg
  have hu : ContDiff ℝ ∞ (fun t => u t) := by
    rw [← he]
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hi : ContDiffAt ℝ ∞ (fun s : ℂ => (s,p,r)) t := by fun_prop
    exact (sol_smooth hA v b (q := (t,p,r)) hg).comp t hi
  let f := pointwise a u
  have hf : ContDiff ℝ ∞ (fun t => f t) :=
    (smooth_eval B).comp ((coeff_smooth_z hA v (0,p,r)).prodMk hu)
  have hs : tsupport f ⊆ closedBall (0 : ℂ) 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro t ht
    apply cutoff_support
    intro h
    apply ht
    change cutoff t = 0 at h
    simp [f, a, h]
  have hbar : barD (fun t => circleInverse B f t) z 1 = f z := by
    simpa only [barD, smul_eq_mul, mul_one] using circleInverse_bar f hf hs hz
  have heq : (fun t => sol hA v b (t,p,r)) = fun t => b + circleInverse B f t :=
    he.trans (funext (fun t => DFunLike.congr_fun (U_equation (circleInverse B) b (hg 0)) t))
  have hd := (circleInverse_smooth f hf).differentiable (by simp) z
  rw [heq, barD_add (differentiableAt_const b) hd, barD_const, zero_add, hbar]
  have hz' : sol hA v b (z,p,r) = u z := congrFun he z
  simp [f, a, hz', cutoff_one hz]

end ParametricBar
end NonlinearBKNMorphism.Dolbeault
