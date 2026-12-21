module
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# The canonical vertical Dolbeault operator

We work on a coordinate neighbourhood with coefficient algebra A. Vector
fields act as derivations over ℂ. In a submersion chart the forms dsᵢ
annihilate exactly V + T⁰¹, where V denotes the vertical (1,0) fields.
This kernel description is the linear input. The bracket condition, its
independence of the choice of projection, and the two differential
operator laws are derived below.
-/

@[expose] public section
noncomputable section
namespace NonlinearBKNMorphism.Vertical

abbrev Fields (A : Type*) [CommRing A] [Algebra ℂ A] := Derivation ℂ A A

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem bracket_mul_left (g : A) (Z W : Fields A) :
    ⁅g • Z, W⁆ = g • ⁅Z, W⁆ - (W g) • Z := by
  ext f
  simp only [Derivation.commutator_apply, smul_apply, sub_apply,
    smul_eq_mul, Derivation.leibniz]
  ring

theorem bracket_mul_right (g : A) (Z W : Fields A) :
    ⁅Z, g • W⁆ = (Z g) • W + g • ⁅Z, W⁆ := by
  ext f
  simp only [Derivation.commutator_apply, smul_apply, add_apply,
    smul_eq_mul, Derivation.leibniz]
  ring

/-- Data of the vertical summand and the antiholomorphic distribution
in adapted coordinates. The projection outside their sum is auxiliary. -/
structure Chart (A : Type*) [CommRing A] [Algebra ℂ A] where
  V : Submodule A (Fields A)
  anti : Submodule A (Fields A)
  base : Set A
  ker : ∀ Z : Fields A, Z ∈ V ⊔ anti ↔ ∀ s ∈ base, Z s = 0
  pr : Fields A →ₗ[A] V
  retract : ∀ W : V, pr W = W
  kill : ∀ Z ∈ anti, pr Z = 0

namespace Chart
variable (C : Chart A)

/-- Lemma 2.11. Enough to test against the base holomorphic coordinates. -/
theorem dbar_bracket_vertical {Z : Fields A} (hz : Z ∈ C.anti) (W : C.V) :
    ⁅Z, W.val⁆ ∈ C.V ⊔ C.anti := by
  apply (C.ker _).mpr
  intro s hs
  have h₁ := (C.ker Z).mp ((show C.anti ≤ C.V ⊔ C.anti from le_sup_right) hz) s hs
  have h₂ := (C.ker W.val).mp ((show C.V ≤ C.V ⊔ C.anti from le_sup_left) W.property) s hs
  rw [Derivation.commutator_apply, h₁, h₂, map_zero, map_zero, sub_zero]

/-- Definition 2.12, with the (0,1) argument restricted below. -/
def projected (Z : Fields A) (W : C.V) : C.V := C.pr ⁅Z, W.val⁆

def dbar (Z : C.anti) (W : C.V) : C.V := C.projected Z W

theorem dbar_independent (π : Fields A →ₗ[A] C.V)
    (hπ : ∀ W : C.V, π W = W) (h₀ : ∀ Z ∈ C.anti, π Z = 0)
    (Z : C.anti) (W : C.V) : C.dbar Z W = π ⁅Z.val, W.val⁆ := by
  obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.mp (C.dbar_bracket_vertical Z.property W)
  unfold dbar projected
  rw [← e, map_add, map_add, C.kill w hw, h₀ w hw, C.retract ⟨v,hv⟩, hπ ⟨v,hv⟩]

theorem projected_add_left (X Y : Fields A) (W : C.V) :
    C.projected (X + Y) W = C.projected X W + C.projected Y W := by
  simp only [projected, add_lie, map_add]

theorem projected_add_right (X : Fields A) (W U : C.V) :
    C.projected X (W + U) = C.projected X W + C.projected X U := by
  simp only [projected, Submodule.coe_add, lie_add, map_add]

theorem projected_mul (g : A) (X : Fields A) (hx : C.pr X = 0) (W : C.V) :
    C.projected (g • X) W = g • C.projected X W := by
  simp only [projected, bracket_mul_left, map_sub, map_smul, hx, smul_zero, sub_zero]

theorem projected_leibniz (g : A) (X : Fields A) (W : C.V) :
    C.projected X (g • W) = (X g) • W + g • C.projected X W := by
  simp only [projected, Submodule.coe_smul_of_tower, bracket_mul_right,
    map_add, map_smul, C.retract]

/-- Lemma 2.13. The result is a one-form in Z. -/
def dbarForm (W : C.V) : C.anti →ₗ[A] C.V where
  toFun Z := C.dbar Z W
  map_add' Z Y := C.projected_add_left Z Y W
  map_smul' g Z := C.projected_mul g Z (C.kill _ Z.property) W

theorem dbar_add (Z : C.anti) (W U : C.V) :
    C.dbar Z (W + U) = C.dbar Z W + C.dbar Z U :=
  C.projected_add_right Z W U

theorem dbar_leibniz (g : A) (Z : C.anti) (W : C.V) :
    C.dbar Z (g • W) = (Z.val g) • W + g • C.dbar Z W :=
  C.projected_leibniz g Z W

/-- Holomorphic coordinate functions annihilated by the antiholomorphic
fields and dual to the vertical frame. No condition on the bracket is
required. -/
theorem dbar_coordinate (Z : C.anti) (W : C.V)
    (z : A) (hol : ∀ X ∈ C.anti, X z = 0) :
    (C.dbar Z W).val z = Z.val (W.val z) := by
  have e : (C.dbar Z W).val z = ⁅Z.val,W.val⁆ z := by
    obtain ⟨v,hv,w,hw,hvw⟩ := Submodule.mem_sup.mp (C.dbar_bracket_vertical Z.property W)
    unfold dbar projected
    rw [← hvw, map_add, C.kill w hw, add_zero, C.retract ⟨v,hv⟩,
      add_apply, hol w hw, add_zero]
  rw [e, Derivation.commutator_apply, hol _ Z.property, map_zero, sub_zero]

/-- In adapted holomorphic coordinates, the canonical operator is precisely
componentwise differentiation, which is the ordinary Dolbeault operator. -/
theorem dbar_eq_componentwise {ι : Type*} (z : ι → A)
    (hol : ∀ i X, X ∈ C.anti → X (z i) = 0)
    (inj : Function.Injective (fun W : C.V => fun i => W.val (z i)))
    (Z : C.anti) (W U : C.V) :
    C.dbar Z W = U ↔ ∀ i, U.val (z i) = Z.val (W.val (z i)) := by
  constructor
  · rintro rfl i
    exact C.dbar_coordinate Z W _ (hol i)
  · intro h
    apply inj
    funext i
    exact (C.dbar_coordinate Z W _ (hol i)).trans (h i).symm

end Chart
end NonlinearBKNMorphism.Vertical
