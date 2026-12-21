import NonlinearBKNMorphism.Geometry.ChernConnections.ChernChartTransition
import Mathlib.Tactic.Module

/-! # The real Chern horizontal field under a smooth unitary change of chart -/

noncomputable section
open Complex
namespace NonlinearHodge.PaperGeometry.ChernConnection

variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
variable {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0)

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
/-- Differentiating a fiber-preserving change of product chart splits
into its base derivative and its holomorphic fiber derivative. -/
theorem product_transition_derivative (F : B × V → V) (p : B × V)
    (smooth : DifferentiableAt ℝ F p)
    (hol : DifferentiableAt ℂ (fun z => F (p.1,z)) p.2) (b : B) (v : V) :
    fderiv ℝ (fun y : B × V => (y.1,F y)) p (b,v) =
      (b, fderiv ℝ (fun s => F (s,p.2)) p.1 b + fderiv ℂ (fun z => F (p.1,z)) p.2 v) := by
  have hs := smooth.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  have hv := smooth.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  have hV : HasFDerivAt (fun z => F (p.1,z))
      ((fderiv ℂ (fun z => F (p.1,z)) p.2).restrictScalars ℝ) p.2 :=
    hol.hasFDerivAt.restrictScalars ℝ
  have he := hv.unique hV
  have hF := (ContinuousLinearMap.fst ℝ B V).hasFDerivAt.prodMk smooth.hasFDerivAt
  have hd : fderiv ℝ (fun y : B × V => (y.1, F y)) p =
      (ContinuousLinearMap.fst ℝ B V).prod (fderiv ℝ F p) := hF.fderiv
  have hbase : fderiv ℝ (fun s => F (s,p.2)) p.1 =
      (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ B V) := hs.fderiv
  rw [hd, hbase]
  apply Prod.ext
  · rfl
  · change fderiv ℝ F p (b,v) = fderiv ℝ F p (b,0) + _
    have hx : (b,v) = (b,0) + (0,v) := by simp
    rw [hx, map_add]
    exact congrArg (fun t => fderiv ℝ F p (b,0) + t)
      (congrArg (fun A : V →L[ℝ] V => A v) he)

section Coefficients

variable {L W : Type*} [AddCommGroup L] [Module ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] {R : Submodule ℝ L}

theorem chartShift_sum (realForm : ∀ a : R, I • a.val ∈ R → a = 0)
    (g : W →ₗ[ℝ] R) (b : W) :
    (chartShift10 realForm g b).val + (chartShift01 realForm g b).val = (g b).val := by
  change ((1/2 : ℝ) • (g b).val + I • (-((1/2 : ℝ) • (g (I • b)).val))) +
    ((1/2 : ℝ) • (g b).val + I • ((1/2 : ℝ) • (g (I • b)).val)) = _
  rw [smul_neg]
  module

/-- Adding the two types of the affine law gives the real horizontal
coefficient and the full logarithmic derivative. -/
theorem chern_real_coefficient_transition (realForm : ∀ a : R, I • a.val ∈ R → a = 0)
    (P : L →ₗ[ℂ] L) (pres : ∀ a : R, P a.val ∈ R)
    (g : W →ₗ[ℝ] R) (b : W) {Ba Bb : ComplexSpan R}
    (change : Ba.val = P Bb.val + (chartShift01 realForm g b).val) :
    (conjugate R realForm Ba).val + Ba.val =
      P ((conjugate R realForm Bb).val + Bb.val) + (g b).val := by
  have ha := chern_change_of_unitary_chart realForm P pres g b change
  rw [ha, change, map_add]
  rw [← chartShift_sum realForm g b]
  abel

end Coefficients

omit [IsScalarTower ℝ ℂ B] in
/-- Apply the derivative of the actual product-coordinate transition to the
horizontal lift. The two input identifications express the vertical push-forward
and the real base derivative in the unitary frame. -/
theorem chern_real_horizontal_transition (F : B × V → V) (p : B × V)
    (smooth : DifferentiableAt ℝ F p) (hol : DifferentiableAt ℂ (fun z => F (p.1,z)) p.2)
    (P : (V → V) →ₗ[ℂ] (V → V)) (pres : ∀ r : K, P r.val ∈ K)
    (g : B →ₗ[ℝ] K) (b : B) {Ba Bb : ComplexSpan K}
    (fiberPush : ∀ a : V → V, P a (F p) = fderiv ℂ (fun z => F (p.1,z)) p.2 (a p.2))
    (baseShift : (g b).val (F p) = fderiv ℝ (fun s => F (s,p.2)) p.1 b)
    (change : Ba.val = P Bb.val + (chartShift01 direct g b).val) :
    fderiv ℝ (fun y : B × V => (y.1,F y)) p
      (b, ((conjugate K direct Bb).val + Bb.val) p.2) =
        (b, ((conjugate K direct Ba).val + Ba.val) (F p)) := by
  rw [product_transition_derivative F p smooth hol]
  refine Prod.ext (by rfl) ?_
  change _ = ((conjugate K direct Ba).val + Ba.val) (F p)
  rw [chern_real_coefficient_transition direct P pres g b change]
  change _ = P _ (F p) + _
  rw [fiberPush, baseShift, add_comm]

end NonlinearHodge.PaperGeometry.ChernConnection
