import NonlinearBKNMorphism.Examples.ProjectiveRadial
import Batteries.Tactic.OpenPrivate

/-!
# Curvature in homogeneous representatives

A constant change of scale preserves the projected connection one-form.
For a varying factor its derivative contributes a vertical multiple of
the representative. Together these facts give the curvature formula
under an arbitrary change of representative and first derivative.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537

open scoped InnerProductSpace ContDiff

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Gauge B E) {x : B} {z : E} {a : ℂ}

private def dilation (a : ℂ) : (B × E) →L[ℝ] B × E :=
  (ContinuousLinearMap.fst ℝ B E).prod (a • ContinuousLinearMap.snd ℝ B E)

open private coefficient_numerator from NonlinearBKNMorphism.Examples.ProjectiveRadial

private theorem coefficient_scale (ha : a ≠ 0) (p u : B × E) :
    coefficient A (dilation a p) ![dilation a u] = coefficient A p ![u] := by
  by_cases hp : p.2 = 0
  · simp [coefficient_eval,dilation,hp]
  have hz : (dilation a p).2 ≠ 0 := smul_ne_zero ha hp
  apply mul_left_cancel₀ (show ⟪(dilation a p).2, (dilation a p).2⟫_ℂ ≠ 0 from
    inner_self_ne_zero.mpr hz)
  rw [coefficient_numerator]
  change ⟪a • p.2,a • u.2 + A p.1 u.1 (a • p.2)⟫_ℂ =
    ⟪a • p.2,a • p.2⟫_ℂ * coefficient A p ![u]
  rw [map_smul,← smul_add, inner_smul_left,inner_smul_right,inner_smul_left,
    inner_smul_right,← coefficient_numerator A p u]
  ring

theorem chern_scale (h : DifferentiableAt ℝ A x) (hz : z ≠ 0) (ha : a ≠ 0)
    (b c : B) (u v : E) :
    chernForm ((-1 : ℝ) • coefficient A) (x,a • z) (b,a • u) (c,a • v) =
      chernForm ((-1 : ℝ) • coefficient A) (x,z) (b,u) (c,v) := by
  let d := dilation (B := B) (E := E) a
  have hm : lineConnection (pulled A) Prod.snd d = coefficient A := by
    funext p
    rw [projected_pullback _ _ _ differentiableAt_snd d.differentiableAt,d.fderiv]
    ext w
    have pair : d ∘ w = ![d (w 0)] := by funext i; fin_cases i; rfl
    change coefficient A (d p) (d ∘ w) = coefficient A p w
    rw [pair,coefficient_scale A ha]
    exact congrArg (fun q => coefficient A p q) (funext fun i => by fin_cases i; rfl)
  have he := chern_pullback (pulled A) Prod.snd d (x := (x,z)) contDiffAt_snd
    d.contDiff.contDiffAt (differentiable_coefficient A h (smul_ne_zero ha hz)) (b,u) (c,v)
  rw [d.fderiv,hm] at he
  refine he.trans ?_
  simp [chernForm,coefficient,extDeriv_smul,neg_div]

/-- Curvature of O(1) is unchanged by rescaling a representative,
including the first derivative of the scale. -/
theorem chern_jet (h : DifferentiableAt ℝ A x) (hz : z ≠ 0) (ha : a ≠ 0)
    (b c : B) (u v : E) (r t : ℂ) :
    chernForm ((-1 : ℝ) • coefficient A) (x,a • z)
      (b,a • u + r • z) (c,a • v + t • z) =
      chernForm ((-1 : ℝ) • coefficient A) (x,z) (b,u) (c,v) := by
  have he (p : B) (w : E) (d : ℂ) :
      (p,a • w + d • z) = (p,a • w) - (0,(-d / a) • a • z) := by
    apply Prod.ext (sub_zero _).symm
    change a • w + d • z = a • w - (-d / a) • a • z
    rw [smul_smul,div_mul_cancel₀ _ ha,neg_smul,sub_neg_eq_add]
  rw [he,he,chern_radial A h (smul_ne_zero ha hz),chern_scale A h hz ha]

end NonlinearBKNMorphism.Subbundles.Projective537
