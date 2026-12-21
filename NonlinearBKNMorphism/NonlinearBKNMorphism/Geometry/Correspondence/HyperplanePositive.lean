import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneForm

/-!
# Positivity of the projective hyperplane metric

The denominator at each point is its own homogeneous lift paired with
the variable lift. The normalized lift is then orthogonal to its first
derivative there. The two real Hessians of the negative log norm are
strictly negative in every nonzero horizontal direction.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology ContDiff InnerProductSpace

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
attribute [local instance] projRealModel projRealTower underlying

open Coupling.Global Subfibrations Bochner

set_option maxHeartbeats 1200000

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def dualLog (z : H) := -Real.log (‖z‖ ^ 2)

private theorem dualLog_smooth {x : H} (hx : x ≠ 0) : ContDiffAt ℝ ∞ dualLog x :=
  ((contDiff_norm_sq ℂ).contDiffAt.log (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).neg

private theorem hessian_dualLog {x v : H} (hx : x ≠ 0) (hv : v ≠ 0)
    (ho : ⟪x,v⟫_ℂ = 0) : fderiv ℝ (fderiv ℝ dualLog) x v v < 0 := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  let e : (H →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  let j := innerSL ℝ v
  have hj : j x = 0 := by
    change ⟪v,x⟫_ℝ = 0
    rw [real_inner_comm,real_inner_eq_re_inner ℂ,ho,map_zero]
  have h₁ : e ∘ fderiv ℝ dualLog =ᶠ[𝓝 x]
      fun z : H => -(‖z‖ ^ 2)⁻¹ * (2 * j z) := by
    filter_upwards [eventually_ne_nhds hx] with z hz
    have hd := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).neg
    change fderiv ℝ (-(fun w : H => Real.log (‖w‖ ^ 2))) z v = _
    rw [hd.fderiv,neg_apply,smul_apply,
      smul_eq_mul,neg_mul]
    simp only [two_smul,add_apply,innerSL_apply_apply,
      j,real_inner_comm v z,two_mul]
  have hf := ((dualLog_smooth hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (fun z : H => -(‖z‖ ^ 2)⁻¹) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt.inv
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).neg
  have hd := (e.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [h₁.fderiv_eq] at hd
  have he := DFunLike.congr_fun hd.symm v
  change fderiv ℝ (fderiv ℝ dualLog) x v v = _ at he
  have hj' : HasFDerivAt (fun z : H => 2 * j z) ((2 : ℝ) • j) x :=
    j.hasFDerivAt.const_mul 2
  have hd' := (hg.hasFDerivAt.mul hj').fderiv
  rw [he]
  change fderiv ℝ ((fun z : H => -(‖z‖ ^ 2)⁻¹) * (fun z => 2 * j z)) x v < 0
  rw [hd',hj,mul_zero,zero_smul,add_zero,smul_apply,
    smul_apply,smul_eq_mul,smul_eq_mul]
  have hm : j v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  rw [hm]
  have hpx := norm_pos_iff.mpr hx
  have hpv := norm_pos_iff.mpr hv
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

private theorem levi_dualLog {x v : H} (hx : x ≠ 0) (hv : v ≠ 0)
    (ho : ⟪x,v⟫_ℂ = 0) : levi dualLog x ![v,Complex.I • v] < 0 := by
  rw [levi_diag (dualLog_smooth hx)]
  exact add_neg (hessian_dualLog hx hv ho)
    (hessian_dualLog hx (smul_ne_zero Complex.I_ne_zero hv) (by rw [inner_smul_right,ho,mul_zero]))

end Hilbert

variable {I : Type} [Fintype I] {K : KahlerBase.{u}}
    (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)

/-- The first Chern form of the hyperplane metric is strictly positive. -/
theorem hyperplane_positive (y : L.Y.carrier) (a : L.Y.model) (ha : a ≠ 0) :
    0 < c.hyperplaneLine.c₁ y ![a,Complex.I • a] := by
  let e := chartAt L.Y.model y
  let x := e y
  let U := c.hyperplaneFrame y
  let f := normalizedChartLift L.Y.model c.lift U y
  let v := fderiv ℂ f x a
  have hy : e.symm x = y := e.left_inv (mem_chart_source _ _)
  have hu : U (c.lift y) ≠ 0 := c.hyperplaneFrame_ne y
  have hx : f x = (U (c.lift y))⁻¹ • c.lift y := by
    change (U (c.lift (e.symm x)))⁻¹ • c.lift (e.symm x) = _
    rw [hy]
  have hn : f x ≠ 0 := hx.symm ▸ smul_ne_zero (inv_ne_zero hu) (c.nonzero y)
  have hv : v ≠ 0 := (map_ne_zero_iff _ (c.immersion y U hu)).mpr ha
  have hf : AnalyticAt ℂ f x := c.analytic y U hu
  have hor : ⟪f x,v⟫_ℂ = 0 := by
    have hu' : U (c.lift (e.symm x)) ≠ 0 := by rwa [hy]
    have hm : U ∘ f =ᶠ[𝓝 x] fun _ => 1 := by
      have he : ContinuousAt e.symm x := e.symm.continuousAt (e.map_source (mem_chart_source _ _))
      filter_upwards [he.eventually ((c.open_nonzero U).eventually_mem hu')] with z hz
      change U ((U (c.lift (e.symm z)))⁻¹ • c.lift (e.symm z)) = 1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hz]
    have hd := (U.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).fderiv
    rw [hm.fderiv_eq,(hasFDerivAt_const (1 : ℂ) x).fderiv] at hd
    have he : ⟪c.lift y,v⟫_ℂ = 0 := DFunLike.congr_fun hd.symm a
    rw [hx,inner_smul_left,he,mul_zero]
  have hweight : c.hyperplaneLine.weightChart y y = dualLog ∘ f := by
    funext z
    change Real.log (‖U (c.lift (e.symm z))‖ ^ 2 / ‖c.lift (e.symm z)‖ ^ 2) =
      -Real.log (‖(U (c.lift (e.symm z)))⁻¹ • c.lift (e.symm z)‖ ^ 2)
    rw [norm_smul,norm_inv,mul_pow,inv_pow,← Real.log_inv,mul_inv_rev,inv_inv,div_eq_inv_mul]
  change 0 < -(4 * Real.pi)⁻¹ * levi (c.hyperplaneLine.weightChart y y) x ![a,Complex.I • a]
  have hpair : (fderiv ℝ f x) ∘ ![a,Complex.I • a] = ![v,Complex.I • v] := by
    rw [(hf.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    funext i
    fin_cases i
    · rfl
    · exact (fderiv ℂ f x).map_smul Complex.I a
  rw [hweight,levi_pull (dualLog_smooth hn) hf.contDiffAt,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,hpair]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) (levi_dualLog hn hv hor)

end NonlinearBKNMorphism.ProjectiveMonodromy
