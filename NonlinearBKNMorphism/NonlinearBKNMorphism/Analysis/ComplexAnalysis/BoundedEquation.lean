import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BoundedTranslation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A bounded linear integral equation with small operator-valued coefficient -/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Topology
open scoped BoundedContinuousFunction ContDiff

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

local notation "𝓕" => ℂ →ᵇ B
local notation "D" => ℂ →ᵇ (B →L[ℂ] B)

private theorem eval_bound (A : D) (u : 𝓕) (z : ℂ) :
    ‖A z (u z)‖ ≤ ‖A‖ * ‖u‖ :=
  ((A z).le_opNorm (u z)).trans
    (mul_le_mul (A.norm_coe_le_norm z) (u.norm_coe_le_norm z)
      (norm_nonneg (u z)) (norm_nonneg A))

private def pointwiseValue (A : D) (u : 𝓕) : 𝓕 :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => A z (u z))
    (A.continuous.clm_apply u.continuous) _ (eval_bound A u)

private def pointwiseLinear : D →ₗ[ℂ] 𝓕 →ₗ[ℂ] 𝓕 :=
  LinearMap.mk₂ ℂ (pointwiseValue (B := B))
    (by intros; ext z; rfl)
    (by intros; ext z; rfl)
    (by intros; ext z; simp [pointwiseValue])
    (by intros; ext z; simp [pointwiseValue])

/-- Multiplication by a field of endomorphisms, jointly bounded in the sup norms. -/
def pointwise : D →L[ℂ] 𝓕 →L[ℂ] 𝓕 :=
  let h : ∀ (A : D) (u : 𝓕), ‖pointwiseLinear A u‖ ≤ 1 * ‖A‖ * ‖u‖ := by
    intro A u
    rw [one_mul]
    exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (eval_bound A u)
  LinearMap.mkContinuous₂ (E := D) (F := 𝓕) (G := 𝓕)
    (σ₁₃ := RingHom.id ℂ) (σ₂₃ := RingHom.id ℂ) pointwiseLinear 1 h

@[simp] theorem pointwise_apply (A : D) (u : 𝓕) (z : ℂ) :
    pointwise A u z = A z (u z) := rfl

theorem norm_pointwise_le (A : D) : ‖pointwise A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u =>
    BoundedContinuousFunction.norm_le_of_nonempty.mpr (eval_bound A u)

variable (T : (ℂ →ᵇ B) →L[ℂ] (ℂ →ᵇ B))

/-- The operator acting on the unknown in the integral equation. -/
def boundedOperator (T : 𝓕 →L[ℂ] 𝓕) : D →L[ℂ] 𝓕 →L[ℂ] 𝓕 :=
  (ContinuousLinearMap.compL ℂ 𝓕 𝓕 𝓕 T).comp pointwise

@[simp] theorem boundedOperator_apply (A : D) (u : 𝓕) :
    boundedOperator T A u = T (pointwise A u) := rfl

theorem norm_boundedOperator_le (A : D) : ‖boundedOperator T A‖ ≤ ‖T‖ * ‖A‖ :=
  (T.opNorm_comp_le (pointwise A)).trans
    (mul_le_mul_of_nonneg_left (norm_pointwise_le A) (norm_nonneg _))

/-- The natural domain of the resolvent. -/
def UnitCoefficient (T : 𝓕 →L[ℂ] 𝓕) (A : D) : Prop := IsUnit (1 - boundedOperator T A)

@[simp] theorem unitCoefficient_zero : UnitCoefficient T 0 := by
  simp [UnitCoefficient]

/-- The resolvent applied to the constant function with value `b`. -/
def U (T : 𝓕 →L[ℂ] 𝓕) (b : B) (A : D) : 𝓕 :=
  Ring.inverse (1 - boundedOperator T A) (BoundedContinuousFunction.const ℂ b)

@[simp] theorem U_zero (b : B) : U T b 0 = BoundedContinuousFunction.const ℂ b := by
  simp [U]

theorem U_equation (b : B) {A : D} (hA : UnitCoefficient T A) :
    U T b A = BoundedContinuousFunction.const ℂ b + T (pointwise A (U T b A)) := by
  apply sub_eq_iff_eq_add.mp
  change (1 - boundedOperator T A) (U T b A) = _
  unfold U
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hA, one_apply_eq_self]

theorem U_unique (b : B) {A : D} (hA : UnitCoefficient T A) {u : 𝓕}
    (hu : u = BoundedContinuousFunction.const ℂ b + T (pointwise A u)) :
    u = U T b A := by
  have h : (1 - boundedOperator T A) u = BoundedContinuousFunction.const ℂ b :=
    sub_eq_iff_eq_add.mpr hu
  unfold U
  rw [← h, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hA, one_apply_eq_self]

theorem pointwise_translate (h : ℂ) (A : D) (u : 𝓕) :
    pointwise (translateBounded h A) (translateBounded h u) =
      translateBounded h (pointwise A u) := rfl

/-- Translating the coefficient translates the solution whenever the resolvents exist. -/
theorem U_translate (b : B) (h : ℂ)
    (ht : ∀ u, T (translateBounded h u) = translateBounded h (T u))
    {A : D} (hA : UnitCoefficient T A) (hAh : UnitCoefficient T (translateBounded h A))
    (z : ℂ) : U T b (translateBounded h A) z = U T b A (z + h) := by
  have hu : translateBounded h (U T b A) = U T b (translateBounded h A) := by
    apply U_unique T b hAh
    rw [pointwise_translate, ht]
    ext w
    exact DFunLike.congr_fun (U_equation T b hA) (w + h)
  exact DFunLike.congr_fun hu.symm z

variable [CompleteSpace B]

theorem unitCoefficient_of_norm_lt {A : D} (hA : ‖T‖ * ‖A‖ < 1) :
    UnitCoefficient T A :=
  (Units.oneSub (boundedOperator T A) ((norm_boundedOperator_le T A).trans_lt hA)).isUnit

private theorem eventually_mul_norm_lt_one {E : Type*} [NormedAddCommGroup E] (C : ℝ) :
    ∀ᶠ x in 𝓝 (0 : E), C * ‖x‖ < 1 := by
  have h : Continuous (fun x : E => C * ‖x‖) := continuous_const.mul continuous_norm
  exact h.continuousAt (x := 0) |>.eventually (gt_mem_nhds (a := 1) (by simp))

theorem unitCoefficient_near {A : D} (hA : UnitCoefficient T A) :
    ∀ᶠ C in 𝓝 A, UnitCoefficient T C := by
  have hc : Continuous (fun C => 1 - boundedOperator T C) :=
    continuous_const.sub (boundedOperator T).continuous
  exact hc.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hA)

theorem eventually_unitCoefficient : ∀ᶠ A in 𝓝 (0 : D), UnitCoefficient T A :=
  unitCoefficient_near T (unitCoefficient_zero T)

theorem U_smooth (b : B) {A : D} (hA : UnitCoefficient T A) :
    ContDiffAt ℂ ∞ (U T b) A := by
  have hi : ContDiffAt ℂ ∞ Ring.inverse (1 - boundedOperator T A) :=
    contDiffAt_ringInverse ℂ (show IsUnit _ from hA).unit
  have hc : ContDiffAt ℂ ∞ (fun C => 1 - boundedOperator T C) A :=
    contDiffAt_const.sub (ContinuousLinearMap.contDiff (E := D) (F := 𝓕 →L[ℂ] 𝓕)
      (𝕜 := ℂ) (boundedOperator T)).contDiffAt
  exact (hi.comp A hc).clm_apply contDiffAt_const

theorem U_smooth_zero (b : B) : ContDiffAt ℂ ∞ (U T b) 0 :=
  U_smooth T b (unitCoefficient_zero T)

/-- The smallness condition on the coefficient is uniform in the translation. -/
theorem eventually_unitCoefficient_translate :
    ∀ᶠ A in 𝓝 (0 : D), ∀ h : ℂ, UnitCoefficient T (translateBounded h A) := by
  filter_upwards [eventually_mul_norm_lt_one (E := D) ‖T‖]
    with A hA k
  exact unitCoefficient_of_norm_lt T (by rw [norm_translateBounded]; exact hA)

/-- Near zero the equations have unique solutions depending smoothly on the coefficient. -/
theorem U_eventually (b : B) :
    ∀ᶠ A in 𝓝 (0 : D), ContDiffAt ℂ ∞ (U T b) A ∧
      (U T b A = BoundedContinuousFunction.const ℂ b + T (pointwise A (U T b A))) ∧
      ∀ u, u = BoundedContinuousFunction.const ℂ b + T (pointwise A u) → u = U T b A := by
  filter_upwards [eventually_unitCoefficient T] with A hA
  exact ⟨U_smooth T b hA, U_equation T b hA, fun _ => U_unique T b hA⟩

theorem U_eventually_translate (b : B)
    (ht : ∀ h u, T (translateBounded h u) = translateBounded h (T u)) :
    ∀ᶠ A in 𝓝 (0 : D), ∀ h z : ℂ, U T b (translateBounded h A) z = U T b A (z + h) := by
  filter_upwards [eventually_unitCoefficient T, eventually_unitCoefficient_translate T]
    with A hA hs h using U_translate T b h (ht h) hA (hs h)

end NonlinearBKNMorphism.Dolbeault
