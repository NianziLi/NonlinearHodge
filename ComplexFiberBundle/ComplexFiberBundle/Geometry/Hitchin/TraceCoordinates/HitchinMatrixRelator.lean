import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinSurfaceRelator
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinAnalyticHolonomy
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Derivatives of the matrix surface relation -/

noncomputable section

open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {A ι : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem val_mul_inv (g : Aˣ) : (g : A) * (↑g⁻¹ : A) = 1 := by
  rw [← Units.val_mul,mul_inv_cancel,Units.val_one]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem val_inv_mul (g : Aˣ) : (↑g⁻¹ : A) * (g : A) = 1 := by
  rw [← Units.val_mul,inv_mul_cancel,Units.val_one]

omit [CompleteSpace A] in
private def unitConjugationLinear (g : Aˣ) : A →ₗ[ℝ] A :=
  (LinearMap.mulRight ℝ (↑g⁻¹ : A)).comp (LinearMap.mulLeft ℝ (g : A))

omit [CompleteSpace A] in
private theorem unitConjugationLinear_inv_apply (g : Aˣ) (v : A) :
    unitConjugationLinear g⁻¹ (unitConjugationLinear g v) = v := by
  change (↑g⁻¹ : A) * ((g : A) * v * (↑g⁻¹ : A)) * (↑(g⁻¹)⁻¹ : A) = v
  rw [inv_inv]
  calc
    _ = ((↑g⁻¹ : A) * (g : A)) * v * ((↑g⁻¹ : A) * (g : A)) := by noncomm_ring
    _ = _ := by rw [val_inv_mul, one_mul, mul_one]

/-- Conjugation of the matrix algebra as a linear representation of its units. -/
def matrixAdjoint : Aˣ →* (A ≃ₗ[ℝ] A) where
  toFun g := LinearEquiv.ofLinear (unitConjugationLinear g) (unitConjugationLinear g⁻¹)
    (by ext v; simpa only [inv_inv, LinearMap.comp_apply, LinearMap.id_apply] using unitConjugationLinear_inv_apply g⁻¹ v)
    (by ext v; exact unitConjugationLinear_inv_apply g v)
  map_one' := by ext v; change (1 : A) * v * 1 = v; simp
  map_mul' g h := by
    ext v
    change (↑(g*h) : A) * v * (↑(g*h)⁻¹ : A) =
      (g : A) * ((h : A) * v * (↑h⁻¹ : A)) * (↑g⁻¹ : A)
    rw [mul_inv_rev]
    simp only [Units.val_mul,mul_assoc]

omit [CompleteSpace A] in
@[simp] theorem matrixAdjoint_apply (g : Aˣ) (v : A) :
    matrixAdjoint g v = (g : A) * v * (↑g⁻¹ : A) := rfl

/-- First variation of a unit-valued curve, translated to the identity on the right. -/
def HasRightDerivative (g : ℝ → Aˣ) (v : A) : Prop :=
  HasDerivAt (fun t => (g t : A)) (v * (g 0 : A)) 0

section Restriction

variable (H : Subgroup Aˣ) (L : Submodule ℝ A)
  (invariant : ∀ (g : H) (v : L), matrixAdjoint g.val v.val ∈ L)

private def restrictedAdjointLinear (g : H) : L →ₗ[ℝ] L :=
  ((matrixAdjoint g.val).toLinearMap.comp L.subtype).codRestrict L (invariant g)

/-- Conjugation restricted to an invariant Lie algebra of a matrix subgroup. -/
def matrixAdjointOn : H →* (L ≃ₗ[ℝ] L) where
  toFun g := LinearEquiv.ofLinear (restrictedAdjointLinear H L invariant g)
    (restrictedAdjointLinear H L invariant g⁻¹)
    (by ext v
        change matrixAdjoint g.val (matrixAdjoint (↑g⁻¹ : Aˣ) v.val) = v.val
        rw [← LinearEquiv.mul_apply, ← map_mul]
        simp)
    (by ext v
        change matrixAdjoint (↑g⁻¹ : Aˣ) (matrixAdjoint g.val v.val) = v.val
        rw [← LinearEquiv.mul_apply, ← map_mul]
        simp)
  map_one' := by
    ext v
    change matrixAdjoint (1 : Aˣ) v.val = v.val
    simp
  map_mul' g h := by
    ext v
    change matrixAdjoint (g.val * h.val) v.val = matrixAdjoint g.val (matrixAdjoint h.val v.val)
    rw [map_mul,LinearEquiv.mul_apply]

omit [CompleteSpace A] in
@[simp] theorem matrixAdjointOn_val (g : H) (v : L) :
    (matrixAdjointOn H L invariant g v : A) = matrixAdjoint g.val v.val := rfl

omit [CompleteSpace A] in
/-- The restricted differential is compatible with the inclusion into
the ambient matrix algebra. -/
theorem relatorDerivative_matrixAdjointOn_val (u : ι × Bool → H)
    (l : List ι) (v : ι × Bool → L) :
    (relatorDerivative (matrixAdjointOn H L invariant) u l v : A) =
      relatorDerivative matrixAdjoint (fun j => (u j).val) l (fun j => (v j).val) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [relatorDerivative_cons, run_handleDerivative, Submodule.coe_add, Submodule.coe_sub,
      matrixAdjointOn_val, ih, commWord, Subgroup.coe_mul, Subgroup.coe_inv]

end Restriction

namespace HasRightDerivative

omit [CompleteSpace A] in
theorem mul {g h : ℝ → Aˣ} {v w : A}
    (dg : HasRightDerivative g v) (dh : HasRightDerivative h w) :
    HasRightDerivative (fun t => g t * h t) (v + matrixAdjoint (g 0) w) := by
  change HasDerivAt _ (v * (g 0 : A)) 0 at dg
  change HasDerivAt _ (w * (h 0 : A)) 0 at dh
  refine (dg.mul dh).congr_deriv ?_
  simp only [matrixAdjoint_apply,Units.val_mul]
  calc
    _ = (v * (g 0 : A)) * (h 0 : A) +
      (g 0 : A) * w * ( (↑(g 0)⁻¹ : A) * (g 0 : A)) * (h 0 : A) := by
      rw [val_inv_mul,mul_one]
      noncomm_ring
    _ = _ := by noncomm_ring

theorem inv {g : ℝ → Aˣ} {v : A} (dg : HasRightDerivative g v) :
    HasRightDerivative (fun t => (g t)⁻¹) (-matrixAdjoint (g 0)⁻¹ v) := by
  change HasDerivAt _ (v * (g 0 : A)) 0 at dg
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) (g 0)).comp_hasDerivAt 0 dg
  have d := h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (Ring.inverse_unit (g t)).symm)
  refine d.congr_deriv ?_
  change -((↑(g 0)⁻¹ : A) * (v * (g 0 : A)) * (↑(g 0)⁻¹ : A)) =
    -((↑(g 0)⁻¹ : A) * v * (↑((g 0)⁻¹)⁻¹ : A)) * (↑(g 0)⁻¹ : A)
  rw [inv_inv,neg_mul]
  noncomm_ring

theorem commutator {g h : ℝ → Aˣ} {v w : A}
    (dg : HasRightDerivative g v) (dh : HasRightDerivative h w) :
    HasRightDerivative (fun t => commWord (g t) (h t))
      (handleDerivative matrixAdjoint (g 0) (h 0) (v,w)) := by
  have d := ((dg.mul dh).mul dg.inv).mul dh.inv
  change HasRightDerivative (fun t => commWord (g t) (h t)) _ at d
  convert d using 1
  simp only [run_handleDerivative, map_neg, ← LinearEquiv.mul_apply, ← map_mul]
  rw [show (g 0 * h 0 * (g 0)⁻¹) * (h 0)⁻¹ = commWord (g 0) (h 0) from rfl]
  abel

/-- The abstract linearized relator is the actual curve derivative of
the word in the ambient matrix algebra. -/
theorem handleWord (u : ℝ → ι × Bool → Aˣ) (v : ι × Bool → A)
    (derivative : ∀ j, HasRightDerivative (fun t => u t j) (v j)) (l : List ι) :
    HasRightDerivative (fun t => Weil.handleWord (u t) l)
      (relatorDerivative matrixAdjoint (u 0) l v) := by
  induction l with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (1 : A)) (0 * 1) 0
    simpa only [zero_mul] using hasDerivAt_const (0 : ℝ) (1 : A)
  | cons i l h =>
    exact (commutator (derivative (i,false)) (derivative (i,true))).mul h

/-- The derivative of an actual family of surface-group representations
lies in the kernel of the surface relation. -/
theorem surfaceFamily_mem_ker {genus : ℕ} (ρ : ℝ → Weil.SurfaceGroup genus →* Aˣ)
    (v : Fin genus × Bool → A)
    (derivative : ∀ j, HasRightDerivative (fun t => ρ t (PresentedGroup.of j)) (v j)) :
    relatorDerivative matrixAdjoint (fun j => ρ 0 (PresentedGroup.of j)) (List.finRange genus) v = 0 := by
  have d := handleWord (fun t j => ρ t (PresentedGroup.of j)) v derivative (List.finRange genus)
  unfold HasRightDerivative at d
  simp only [Weil.representation_relation, Units.val_one, mul_one] at d
  exact d.unique (hasDerivAt_const (0 : ℝ) 1)

end HasRightDerivative
/-- The unit whose value is the Banach-algebra exponential. -/
def exponentialUnit (v : A) : Aˣ :=
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  (NormedSpace.isUnit_exp v).unit

@[simp] theorem exponentialUnit_val (v : A) :
    (exponentialUnit v : A) = NormedSpace.exp v := IsUnit.unit_spec _

@[simp] theorem exponentialUnit_zero : exponentialUnit (0 : A) = 1 := by
  apply Units.ext
  rw [exponentialUnit_val,NormedSpace.exp_zero,Units.val_one]

/-- Differentiate the actual simultaneous conjugation curves in
right-translated coordinates. -/
theorem hasRightDerivative_exponentialConjugation (q : A) (g : Aˣ) :
    HasRightDerivative (fun t : ℝ => exponentialUnit (t • q) * g * (exponentialUnit (t • q))⁻¹)
      (q - matrixAdjoint g q) := by
  have expCurve : HasRightDerivative (fun t : ℝ => exponentialUnit (t • q)) q := by
    have d := hasDerivAt_exp_smul_const' q (0 : ℝ)
    simpa [HasRightDerivative,NormedSpace.exp_zero] using d
  have constant : HasRightDerivative (fun _ : ℝ => g) 0 := by
    simpa only [HasRightDerivative,zero_mul] using hasDerivAt_const (0 : ℝ) (g : A)
  have derivative := (expCurve.mul constant).mul expCurve.inv
  simpa only [zero_smul,exponentialUnit_zero, map_zero,add_zero,inv_one,map_one,
    one_mul,map_neg,sub_eq_add_neg] using! derivative

/-- Generator coordinates obtained by left multiplying each generator
by the exponential of a varying Lie algebra element. -/
def exponentialGenerators (L : Submodule ℝ A) (u : ι × Bool → Aˣ)
    (v : ι × Bool → L) (j : ι × Bool) : Aˣ :=
  exponentialUnit (v j : A) * u j

@[simp] theorem exponentialGenerators_zero (L : Submodule ℝ A) (u : ι × Bool → Aˣ) :
    exponentialGenerators L u 0 = u := by
  funext j
  change exponentialUnit (0 : A) * u j = u j
  rw [exponentialUnit_zero,one_mul]

/-- The generator relation as a matrix-valued function in exponential coordinates. -/
def exponentialRelator (L : Submodule ℝ A) (u : ι × Bool → Aˣ) (l : List ι)
    (v : ι × Bool → L) : A :=
  (↑(Weil.handleWord (exponentialGenerators L u v) l : Aˣ) : A)

section CoordinateCalculus

variable [Fintype ι]

/-- The ambient matrix relation is smooth in these generator coordinates. -/
theorem contDiffAt_exponentialRelator (L : Submodule ℝ A) (u : ι × Bool → Aˣ)
    (l : List ι) (v : ι × Bool → L) :
    ContDiffAt ℝ ∞ (exponentialRelator L u l) v := by
  have eval (j : ι × Bool) :
      ContDiffAt ℝ ∞ (fun x => (exponentialGenerators L u x j : A)) v := by
    have hp : ContDiffAt ℝ ∞ (fun x : ι × Bool → L => (x j : A)) v :=
      L.subtypeL.contDiff.contDiffAt.comp v (contDiffAt_apply ℝ (fun _ : ι × Bool => L) j v)
    have he : ContDiffAt ℝ ∞ NormedSpace.exp (v j : A) :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) (v j : A)).contDiffAt
    simpa only [exponentialGenerators,Units.val_mul,exponentialUnit_val] using!
      (he.comp v hp).mul (contDiffAt_const (c := (u j : A)))
  have inv (j : ι × Bool) :
      ContDiffAt ℝ ∞ (fun x => (↑(exponentialGenerators L u x j)⁻¹ : A)) v := by
    have h := (contDiffAt_ringInverse ℝ (exponentialGenerators L u v j)).comp v (eval j)
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => (Ring.inverse_unit (exponentialGenerators L u x j)).symm)
  induction l with
  | nil => exact contDiffAt_const
  | cons i l ih =>
    have head := ((((eval (i,false)).mul (eval (i,true))).mul (inv (i,false))).mul (inv (i,true)))
    exact head.mul ih

/-- The Fréchet derivative, evaluated on all Lie algebra coordinate
directions, agrees with the linearized surface relation. -/
theorem fderiv_exponentialRelator_apply (L : Submodule ℝ A) (u : ι × Bool → Aˣ) (l : List ι)
    (v : ι × Bool → L) :
    fderiv ℝ (exponentialRelator L u l) 0 v =
      relatorDerivative matrixAdjoint u l (fun j => (v j : A)) * (↑(Weil.handleWord u l : Aˣ) : A) := by
  have d := ((contDiffAt_exponentialRelator L u l 0).differentiableAt (by norm_num)).hasFDerivAt
  have line : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul, id_eq] using! (hasDerivAt_id (0 : ℝ)).smul_const v
  have dcomp := d.comp_hasDerivAt_of_eq 0 line (zero_smul _ _).symm
  have dgen (j : ι × Bool) :
      HasRightDerivative (fun t : ℝ => exponentialGenerators L u (t • v) j) (v j : A) := by
    have e := hasDerivAt_exp_smul_const' (v j : A) (0 : ℝ)
    rw [zero_smul,NormedSpace.exp_zero,mul_one] at e
    have ej := e.mul (hasDerivAt_const (0 : ℝ) (u j : A))
    simpa [HasRightDerivative,exponentialGenerators,exponentialUnit_val] using! ej
  have word := HasRightDerivative.handleWord (fun t : ℝ => exponentialGenerators L u (t • v))
    (fun j => (v j : A)) dgen l
  unfold HasRightDerivative at word
  apply dcomp.unique
  simpa only [zero_smul,exponentialGenerators_zero] using! word

end CoordinateCalculus

end NonlinearHodge.PaperGeometry.RelativeHolonomy