module
public import NonlinearBKNMorphism.Geometry.Vertical.Pullback

/-!
# Adapted coordinates for the canonical operator

Here the vertical summand, projection and (0,1)-distribution are
constructed from the coordinate functions and Γ. This derives the
kernel description used in Lemma 2.11 without any Frobenius or
holomorphicity condition on Γ.
-/
@[expose] public section
noncomputable section
namespace NonlinearBKNMorphism.Vertical

variable {A ι κ : Type*} [CommRing A] [Algebra ℂ A]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The base coordinates, their conjugates, the fiber coordinates,
and the coordinate fields ∂α in the fiber. -/
structure Coordinates (A ι κ : Type*) [CommRing A] [Algebra ℂ A] [DecidableEq ι] where
  s : κ → A
  sb : κ → A
  z : ι → A
  dz : ι → Fields A
  ds : ∀ i j, dz i (s j) = 0
  dsb : ∀ i j, dz i (sb j) = 0
  dual : ∀ i k, dz i (z k) = if i = k then 1 else 0

namespace Coordinates
variable (P : Coordinates A ι κ) (Γ : κ → ι → A)

/-- A vertical vector field with coefficients w. -/
def field : (ι → A) →ₗ[A] Fields A where
  toFun w := ∑ i, w i • P.dz i
  map_add' u w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a w := by simp [Finset.smul_sum, smul_smul]

omit [Fintype κ] in
theorem field_apply (w : ι → A) (f : A) :
    P.field w f = ∑ i, w i * P.dz i f := by
  change (∑ i, w i • P.dz i) f = _
  rw [sum_apply]
  simp

omit [Fintype κ] in
@[simp] theorem field_base (w : ι → A) (j : κ) : P.field w (P.s j) = 0 := by
  simp [field_apply, P.ds]

omit [Fintype κ] in
@[simp] theorem field_baseBar (w : ι → A) (j : κ) : P.field w (P.sb j) = 0 := by
  simp [field_apply, P.dsb]

omit [Fintype κ] in
@[simp] theorem field_coordinate (w : ι → A) (i : ι) : P.field w (P.z i) = w i := by
  simp [field_apply, P.dual]

def coeff : Fields A →ₗ[A] (ι → A) where
  toFun X i := X (P.z i) - ∑ j, Γ j i * X (P.sb j)
  map_add' X Y := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
    abel
  map_smul' a X := by
    ext i
    simp [mul_sub, Finset.mul_sum, mul_left_comm]

@[simp] theorem coeff_field (w : ι → A) : P.coeff Γ (P.field w) = w := by
  ext i
  simp [coeff]

def baseComponent : Fields A →ₗ[A] (κ → A) where
  toFun X j := X (P.s j)
  map_add' X Y := by ext; simp
  map_smul' a X := by ext; simp

abbrev vertical := LinearMap.range P.field

def anti := LinearMap.ker P.baseComponent ⊓ LinearMap.ker (P.coeff Γ)

omit [Fintype ι] in
theorem anti_iff (Z : Fields A) :
    Z ∈ P.anti Γ ↔ (∀ j, Z (P.s j) = 0) ∧ P.coeff Γ Z = 0 := by
  simp [anti, LinearMap.mem_ker, funext_iff, baseComponent]

theorem kernel (Z : Fields A) :
    Z ∈ P.vertical ⊔ P.anti Γ ↔ ∀ s ∈ Set.range P.s, Z s = 0 := by
  constructor
  · intro h
    obtain ⟨X,⟨w,rfl⟩,Y,hy,rfl⟩ := Submodule.mem_sup.mp h
    rintro _ ⟨j,rfl⟩
    rw [add_apply, field_base, ((P.anti_iff Γ _).mp hy).1, zero_add]
  · intro h
    refine Submodule.mem_sup.mpr
      ⟨P.field (P.coeff Γ Z), ⟨_,rfl⟩, Z - P.field (P.coeff Γ Z), ?_, add_sub_cancel _ _⟩
    rw [anti_iff]
    exact ⟨fun j => by rw [sub_apply, field_base, sub_zero, h _ ⟨j,rfl⟩],
      by rw [map_sub, coeff_field, sub_self]⟩

def chart : Chart A where
  V := P.vertical
  anti := P.anti Γ
  base := Set.range P.s
  ker := P.kernel Γ
  pr := P.field.rangeRestrict.comp (P.coeff Γ)
  retract := by
    rintro ⟨X,w,rfl⟩
    apply Subtype.ext
    change P.field (P.coeff Γ (P.field w)) = P.field w
    rw [coeff_field]
  kill Z h := by
    apply Subtype.ext
    change P.field (P.coeff Γ Z) = 0
    rw [((P.anti_iff Γ _).mp h).2, map_zero]

def sectionField (w : ι → A) : (P.chart Γ).V := ⟨P.field w,w,rfl⟩

theorem projected_coordinate (X : Fields A) (i : ι) :
    ((P.chart Γ).pr X).val (P.z i) = P.coeff Γ X i :=
  P.field_coordinate _ _

/-- Equation (induced dbar) in any antiholomorphic direction. The last
term differentiates Γ vertically. -/
theorem induced_dbar (Z : (P.chart Γ).anti) (w : ι → A) (i : ι) :
    ((P.chart Γ).dbar Z (P.sectionField Γ w)).val (P.z i) =
      Z.val (w i) - ∑ j, (P.field w (Γ j i)) * Z.val (P.sb j) := by
  have hz : Z.val (P.z i) = ∑ j, Γ j i * Z.val (P.sb j) :=
    sub_eq_zero.mp (congrFun (((P.anti_iff Γ _).mp Z.property).2) i)
  change ((P.chart Γ).pr ⁅Z.val, P.field w⁆).val (P.z i) = _
  rw [projected_coordinate]
  change ⁅Z.val,P.field w⁆ (P.z i) - ∑ j, Γ j i * ⁅Z.val,P.field w⁆ (P.sb j) = _
  simp only [Derivation.commutator_apply, P.field_coordinate, P.field_baseBar, hz,
    map_zero, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, zero_sub,
    mul_neg, Finset.sum_neg_distrib]
  rw [sub_neg_eq_add, sub_add_eq_sub_sub, sub_right_comm, sub_add_cancel]
  simp [mul_comm]

/-- In a holomorphic chart Γ = 0 the vertical operator is componentwise. -/
theorem holomorphic_dbar (Z : (P.chart 0).anti) (w : ι → A) (i : ι) :
    ((P.chart 0).dbar Z (P.sectionField 0 w)).val (P.z i) = Z.val (w i) := by
  rw [P.induced_dbar]
  simp

end Coordinates
end NonlinearBKNMorphism.Vertical
