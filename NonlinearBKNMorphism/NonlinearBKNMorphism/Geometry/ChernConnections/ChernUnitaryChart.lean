import NonlinearBKNMorphism.Geometry.ChernConnections.ChernConnection
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultOperator
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.MixedBracket

/-! # The Chern lift in a unitary product chart -/

noncomputable section
open Complex
namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

section RealForm
variable {L : Type*} [AddCommGroup L] [Module ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
variable {K : Submodule ℝ L} (direct : ∀ b : K, I • b.val ∈ K → b = 0)

/-- Multiplication by i rotates the two real components of the span. -/
def rotate (z : ComplexSpan K) : ComplexSpan K :=
  let r := (split K direct).symm z
  split K direct (-r.2, r.1)

@[simp] theorem rotate_val (z : ComplexSpan K) : (rotate direct z).val = I • z.val := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (split K direct).surjective z
  simp only [rotate, LinearEquiv.symm_apply_apply]
  change (-b).val + I • a.val = I • (a.val + I • b.val)
  rw [smul_add, smul_smul, I_mul_I, neg_one_smul, Submodule.coe_neg, add_comm]

theorem conjugate_rotate (z : ComplexSpan K) :
    (conjugate K direct (rotate direct z)).val = -(I • (conjugate K direct z).val) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (split K direct).surjective z
  simp only [rotate, LinearEquiv.symm_apply_apply, conjugate_split]
  change (-b).val + I • (-a).val = -(I • (a.val + I • (-b).val))
  rw [smul_add, smul_smul, I_mul_I, neg_one_smul]
  simp [add_comm]

/-- Conjugation on the span of K acts conjugate-linearly, including when
this span is a proper subspace of all holomorphic vector fields. -/
theorem conjugate_of_smul {z w : ComplexSpan K} (c : ℂ) (hw : w.val = c • z.val) :
    (conjugate K direct w).val = (star c) • (conjugate K direct z).val := by
  have splitScalar (b : ℂ) (v : L) : b • v = b.re • v + b.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im b]
    rw [add_smul, mul_smul]
    exact congrArg₂ HAdd.hAdd (IsScalarTower.algebraMap_smul ℂ b.re v)
      (IsScalarTower.algebraMap_smul ℂ b.im (I • v))
  have ew : w = c.re • z + c.im • rotate direct z := by
    apply Subtype.ext
    change w.val = c.re • z.val + c.im • (rotate direct z).val
    rw [hw, rotate_val, splitScalar]
  rw [ew, map_add, map_smul, map_smul, splitScalar]
  change c.re • (conjugate K direct z).val + c.im • (conjugate K direct (rotate direct z)).val =
    (star c).re • (conjugate K direct z).val + (star c).im • (I • (conjugate K direct z).val)
  rw [conjugate_rotate]
  simp

end RealForm

section Chart
variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0)

/-- The vertical coefficient of the given (0,1) operator is a field on the
model fiber for each base point and conjugate base tangent. -/
structure OperatorCoefficients (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (K : Submodule ℝ (V → V)) where
  field : B → Conj B →ₗ[ℂ] (V → V)
  inSpan : ∀ s b, field s b ∈ ComplexSpan K

variable (D : OperatorCoefficients B K)

def spanValue (s b : B) : ComplexSpan K := ⟨D.field s (toConj b), D.inSpan _ _⟩

def chernCoefficient (s : B) : B →ₗ[ℂ] (V → V) where
  toFun b := (conjugate K direct (spanValue D s b)).val
  map_add' x y := by
    have h : spanValue D s (x+y) = spanValue D s x + spanValue D s y :=
      Subtype.ext ((D.field s).map_add _ _)
    rw [h, map_add]
    rfl
  map_smul' c b := by
    have h : (spanValue D s (c • b)).val = (star c) • (spanValue D s b).val := by
      change D.field s (toConj (F := B) (c • b)) = _
      rw [toConj_smul, map_smul]
      rfl
    simpa using conjugate_of_smul direct (star c) h


private def doubleConj : B →ₗ[ℂ] Conj (Conj B) where
  toFun b := toConj (toConj b)
  map_add' _ _ := rfl
  map_smul' c b := by
    rw [toConj_smul, toConj_smul]
    simp

/-- The holomorphic part in the chosen unitary product coordinates. -/
def holBlock (p : B × V) : B →ₗ[ℂ] B × V :=
  LinearMap.id.prod ((LinearMap.proj p.2).comp (chernCoefficient direct D p.1))

/-- The vertical holomorphic coefficient of the given Dolbeault operator. -/
def vertical01 (p : B × V) : Conj B →ₗ[ℂ] B × V :=
  (LinearMap.inr ℂ B V).comp ((LinearMap.proj p.2).comp (D.field p.1))

def productDbar (p : B × V) : DolbeaultOperator (LinearMap.fst ℂ B V) :=
  ⟨(vertical01 D p).prod LinearMap.id, fun _ => rfl, fun _ => rfl⟩

/-- The two blocks of the lift in the (1,0) and conjugate tangent spaces
of the product chart. -/
def chernHorizontal (p : B × V) : B →ₗ[ℂ] SplitComplexification (B × V) :=
  (holBlock direct D p).prod ((conjMap (vertical01 D p)).comp doubleConj)

def conjugateHorizontal (p : B × V) : Conj B →ₗ[ℂ] SplitComplexification (B × V) :=
  (vertical01 D p).prod (conjMap (holBlock direct D p))

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] in
theorem chernHorizontal_projects (p : B × V) (b : B) :
    projection (LinearMap.fst ℂ B V) (chernHorizontal direct D p b) = (b, 0) := rfl

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] in
/-- The conjugate horizontal lift modulo the conjugate vertical tangent
equals the prescribed Dolbeault operator. -/
theorem chern_purity (p : B × V) :
    (quotientProjection (LinearMap.fst ℂ B V)).comp (conjugateHorizontal direct D p) =
      (productDbar D p).val := rfl

/-- Holomorphicity of both real components gives holomorphicity everywhere
on the model fiber for any vector field in their complex span. -/
theorem span_holomorphic
    (hol : ∀ a : K, Differentiable ℂ a.val) (u : ComplexSpan K) :
    Differentiable ℂ u.val := by
  obtain ⟨⟨a,b⟩, he⟩ := u.property
  change a.val + I • b.val = u.val at he
  rw [← he]
  exact (hol a).add ((hol b).const_smul I)

theorem chern_relative (hol : ∀ a : K, Differentiable ℂ a.val)
    (p : B × V) (b w : B) (v : V)
    (smooth : DifferentiableAt ℝ (fun y : B × V => chernCoefficient direct D y.1 b y.2) p) :
    MixedBracket.projected (fun y : B × V => chernCoefficient direct D y.1 b y.2)
      w p (0, v) = 0 :=
  MixedBracket.projected_vertical_eq_zero smooth
    (span_holomorphic hol (conjugate K direct (spanValue D p.1 b)) p.2) w v

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] in
/-- On a real base direction, the vertical component of horizontal transport
is obtained by adding the holomorphic coefficients of the two lifts. -/
theorem realHorizontal_eq (p : B × V) (b : B) :
    ((chernHorizontal direct D p b).1 + (conjugateHorizontal direct D p (toConj b)).1).2 =
      realHorizontalCoefficient K direct (fun s => spanValue D s b) p := rfl

/-- Purity, the vertical-bracket condition for relative holomorphicity,
and vanishing of the relative Lie derivative in one unitary chart. -/
theorem chern_unitary_chart (hol : ∀ a : K, Differentiable ℂ a.val)
    (ω : V → V →L[ℝ] V →L[ℝ] ℝ) (p : B × V) (b : B)
    (smoothA : DifferentiableAt ℝ (fun y : B × V => chernCoefficient direct D y.1 b y.2) p)
    (smoothR : DifferentiableAt ℝ (realHorizontalCoefficient K direct (fun s => spanValue D s b)) p)
    (smoothω : ∀ v w, DifferentiableAt ℝ (fun z => ω z v w) p.2)
    (symmetry : ∀ (A : V → V), A ∈ K → ∀ z v w, UnitaryProduct.lieDerivative ω A z v w = 0) :
    (quotientProjection (LinearMap.fst ℂ B V)).comp (conjugateHorizontal direct D p) =
        (productDbar D p).val ∧
    (∀ v : V, MixedBracket.projected
      (fun y : B × V => chernCoefficient direct D y.1 b y.2) b p (0, v) = 0) ∧
    (∀ v w : V, UnitaryProduct.horizontalLieDerivative ω
      (fun y => ((chernHorizontal direct D y b).1 + (conjugateHorizontal direct D y (toConj b)).1).2)
      b p v w = 0) :=
  ⟨chern_purity direct D p, fun v => chern_relative direct D hol p b b v smoothA,
    fun v w => chern_preserves_model_form K direct ω (fun s => spanValue D s b)
      p b v w smoothR smoothω symmetry⟩

end Chart
end NonlinearHodge.PaperGeometry.ChernConnection
