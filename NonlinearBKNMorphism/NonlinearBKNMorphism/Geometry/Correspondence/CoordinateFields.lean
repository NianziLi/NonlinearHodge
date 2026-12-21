import NonlinearBKNMorphism.Geometry.Correspondence.LocalAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# Horizontal and vertical fields from their ordinary coefficients

We lift a family of vertical coefficients into the projectable Lie
algebra. The two horizontal parts are the complex-linear and
antilinear parts of one real lift. The bracket tests for real lifts
and vertical fields are expressed using ordinary real derivatives.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.LocalField

open Filter TopologicalSpace NonlinearHodge.PaperGeometry
open scoped ContDiff Topology

universe u v

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens (B × F)} {x : B × F}

variable {ι : Type v}

attribute [local instance 100] LieRing.ofAssociativeRing

def includeVertical (U : Opens (B × F)) (ι : Type v) :
    (ι → functions U) →ₗ[ℂ] fields U ι where
  toFun := vertical
  map_add' Z W := Subtype.ext (by simpa [vertical,projectable] using op_add 0 0 0 0 Z W)
  map_smul' c Z := by
    apply Subtype.ext
    funext i
    change op 0 0 (c • Z) i = c • op 0 0 Z i
    simp [op,realAct_vertical]

def horizontal (Γ : B →ₗ[ℝ] (ι → functions U)) : B →ₗ[ℝ] fields U ι where
  toFun a := projectable a 0 (Γ a)
  map_add' a b := Subtype.ext (by simpa [projectable] using op_add a 0 b 0 (Γ a) (Γ b))
  map_smul' r a := Subtype.ext (by simpa [projectable] using op_smul r a 0 (Γ a))

section Split

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [Module ℝ T] [IsScalarTower ℝ ℂ T]
    (A : B →ₗ[ℝ] T)

private def linearRaw : B →ₗ[ℝ] T where
  toFun b := A b - Complex.I • A (Complex.I • b)
  map_add' a b := by rw [smul_add,map_add,map_add,smul_add]; abel
  map_smul' r b := by
    change A _ - _ = r • (A b - Complex.I • A (Complex.I • b))
    rw [smul_comm Complex.I r,map_smul,map_smul A r,smul_comm Complex.I r,smul_sub]

private def antiRaw : B →ₗ[ℝ] T where
  toFun b := A b + Complex.I • A (Complex.I • b)
  map_add' a b := by rw [smul_add,map_add,map_add,smul_add]; abel
  map_smul' r b := by
    change A _ + _ = r • (A b + Complex.I • A (Complex.I • b))
    rw [smul_comm Complex.I r,map_smul,map_smul A r,smul_comm Complex.I r,smul_add]

/-- Twice the complex-linear part. -/
def linearPart : B →ₗ[ℂ] T where
  toFun := linearRaw A
  map_add' := map_add _
  map_smul' z b := by
    have hi : linearRaw A (Complex.I • b) = Complex.I • linearRaw A b := by
      change A (Complex.I • b) - Complex.I • A (Complex.I • Complex.I • b) =
        Complex.I • (A b - Complex.I • A (Complex.I • b))
      simp [smul_smul,smul_sub,add_comm]
    change linearRaw A (z • b) = z • linearRaw A b
    rw [smul_complex z b,smul_complex z (linearRaw A b),map_add,map_smul,
      map_smul (linearRaw A) z.im,hi]

/-- Twice the complex-antilinear part. -/
def antiPart : B →ₗ⋆[ℂ] T where
  toFun := antiRaw A
  map_add' := map_add _
  map_smul' z b := by
    have hi : antiRaw A (Complex.I • b) = -(Complex.I • antiRaw A b) := by
      change A (Complex.I • b) + Complex.I • A (Complex.I • Complex.I • b) =
        -(Complex.I • (A b + Complex.I • A (Complex.I • b)))
      simp [smul_smul,smul_add]
    change antiRaw A (z • b) = (starRingEnd ℂ z) • antiRaw A b
    rw [smul_complex z b,smul_complex (starRingEnd ℂ z) (antiRaw A b),map_add,map_smul,
      map_smul (antiRaw A) z.im,hi,Complex.conj_re,Complex.conj_im,neg_smul,smul_neg]

def plusPart : B →ₗ[ℂ] T := (2 : ℝ)⁻¹ • linearPart A
def minusPart : B →ₗ⋆[ℂ] T := (2 : ℝ)⁻¹ • antiPart A

theorem sum_parts (b : B) : plusPart A b + minusPart A b = A b := by
  change (2 : ℝ)⁻¹ • (A b - Complex.I • A (Complex.I • b)) +
    (2 : ℝ)⁻¹ • (A b + Complex.I • A (Complex.I • b)) = A b
  rw [← smul_add,sub_add_add_cancel,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

end Split

theorem projectable_add (a b c d : B) (Z W : ι → functions U) :
    projectable a b Z + projectable c d W = projectable (a + c) (b + d) (Z + W) :=
  Subtype.ext (op_add _ _ _ _ _ _).symm

theorem projectable_smul (r : ℝ) (a b : B) (Z : ι → functions U) :
    r • projectable a b Z = projectable (r • a) (r • b) (r • Z) :=
  Subtype.ext (op_smul _ _ _ _).symm

theorem projectable_I (a b : B) (Z : ι → functions U) :
    Complex.I • projectable a b Z = projectable (-b) a (Complex.I • Z) :=
  Subtype.ext (op_I _ _ _).symm

theorem projectable_neg (a b : B) (Z : ι → functions U) :
    -projectable a b Z = projectable (-a) (-b) (-Z) := by
  have h := projectable_smul (-1 : ℝ) a b Z
  simp only [neg_one_smul,neg_one_smul ℝ Z] at h
  exact h

variable (Γ : B →ₗ[ℝ] (ι → functions U))

theorem horizontal_plus (a : B) :
    plusPart (horizontal Γ) a =
      projectable ((2 : ℝ)⁻¹ • a) ((2 : ℝ)⁻¹ • (-(Complex.I • a))) (plusPart Γ a) := by
  change (2 : ℝ)⁻¹ • (projectable a 0 (Γ a) - Complex.I • projectable (Complex.I • a) 0
    (Γ (Complex.I • a))) = _
  rw [sub_eq_add_neg,projectable_I,projectable_neg,projectable_add,projectable_smul,
    neg_zero,neg_zero,add_zero,zero_add,← sub_eq_add_neg]
  rfl

theorem horizontal_minus (a : B) :
    minusPart (horizontal Γ) a =
      projectable ((2 : ℝ)⁻¹ • a) ((2 : ℝ)⁻¹ • (Complex.I • a)) (minusPart Γ a) := by
  change (2 : ℝ)⁻¹ • (projectable a 0 (Γ a) + Complex.I • projectable (Complex.I • a) 0
    (Γ (Complex.I • a))) = _
  rw [projectable_I,projectable_add,projectable_smul,neg_zero,add_zero,zero_add]
  rfl

theorem symbol_plus [Nontrivial F] (i : ι) (hx : x ∈ U) (a : B) :
    symbol (plusPart (horizontal Γ) a) = (a,0) := by
  rw [horizontal_plus,symbol_projectable i hx,smul_comm Complex.I (2 : ℝ)⁻¹,smul_neg,
    smul_smul Complex.I Complex.I, Complex.I_mul_I,neg_one_smul,neg_neg,sub_self,
    ← two_smul ℝ,smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem symbol_minus [Nontrivial F] (i : ι) (hx : x ∈ U) (a : B) :
    symbol (minusPart (horizontal Γ) a) = (0,a) := by
  rw [horizontal_minus,symbol_projectable i hx,smul_comm Complex.I (2 : ℝ)⁻¹,
    smul_smul Complex.I Complex.I, Complex.I_mul_I,neg_one_smul,smul_neg,add_neg_cancel,
    sub_neg_eq_add,← two_smul ℝ,smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

def bracket (a b : B) (Z W : ι → functions U) (i : ι) :=
  realAct a (Z i) (W i) - realAct b (W i) (Z i)

theorem bracket_val (a b : B) (Z W : ι → functions U) (i : ι) (ht : x ∈ U) :
    (bracket a b Z W i).val x =
      fderiv ℝ (W i).val x (a,(Z i).val x) - fderiv ℝ (Z i).val x (b,(W i).val x) := by
  rw [bracket,Submodule.coe_sub,Pi.sub_apply,realAct_val _ _ _ ht,realAct_val _ _ _ ht]

theorem bracket_lie (a b : B) (Z W : ι → functions U) :
    ⁅projectable a 0 Z,projectable b 0 W⁆ = includeVertical U ι (bracket a b Z W) := by
  rw [projectable_lie]
  change vertical _ = vertical _
  simp [op]
  rfl

theorem injective_vertical : Function.Injective (includeVertical U ι) := by
  intro Z W h
  change projectable 0 0 Z = projectable 0 0 W at h
  simpa using congrArg parts h

def embed (k : Submodule ℝ (ι → functions U)) : Submodule ℝ (fields U ι) :=
  k.map ((includeVertical U ι).restrictScalars ℝ)

theorem mem_embed {Z : ι → functions U} {k : Submodule ℝ (ι → functions U)} :
    includeVertical U ι Z ∈ embed k ↔ Z ∈ k := by
  constructor
  · rintro ⟨W,hW,h⟩
    exact (injective_vertical h) ▸ hW
  · intro h
    exact ⟨Z,h,rfl⟩

def embedMap (k : Submodule ℝ (ι → functions U)) : k →ₗ[ℝ] embed k :=
  ((includeVertical U ι).restrictScalars ℝ).submoduleMap k

def retract (k : Submodule ℝ (ι → functions U)) : embed k →ₗ[ℝ] k where
  toFun q := ⟨parts q.val,by
    obtain ⟨Z,hZ,h⟩ := q.property
    rw [← h]
    exact (parts_projectable 0 0 Z).symm ▸ hZ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem retract_apply (k : Submodule ℝ (ι → functions U)) (Z : ι → functions U)
    (h : includeVertical U ι Z ∈ embed k) :
    (retract k ⟨_,h⟩).val = Z := parts_projectable 0 0 Z


end NonlinearBKNMorphism.Coupling.LocalField
