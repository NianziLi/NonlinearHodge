import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local signs in the plane

A finite Boolean combination of regular real analytic inequalities is
described locally by their signs. A shear can always be chosen so that
none of the differentials vanish on the new vertical direction.
-/

open Set Filter Topology
noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection

abbrev Plane := ℝ × ℝ

def SignLocal (A : Set Plane) (p : Plane) : Prop :=
  ∃ (n : ℕ) (F : Fin n → Plane → ℝ),
    (∀ i, AnalyticAt ℝ (F i) p ∧ fderiv ℝ (F i) p ≠ 0) ∧
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      (∀ i, 0 < F i x ↔ 0 < F i y) → (x ∈ A ↔ y ∈ A)

/-- The new vertical vector is (r, 1). -/
def turn (r : ℝ) : Plane ≃L[ℝ] Plane :=
  (show Plane ≃ₗ[ℝ] Plane from {
    toFun := fun p => (p.1 + r * p.2,p.2)
    invFun := fun p => (p.1 - r * p.2,p.2)
    map_add' := by
      intro p q
      apply Prod.ext
      · change p.1 + q.1 + r * (p.2 + q.2) = p.1 + r * p.2 + (q.1 + r * q.2)
        ring
      · rfl
    map_smul' := by
      intro a p
      apply Prod.ext
      · change a * p.1 + r * (a * p.2) = a * (p.1 + r * p.2)
        ring
      · rfl
    left_inv := by intro p; exact Prod.ext (add_sub_cancel_right _ _) rfl
    right_inv := by intro p; exact Prod.ext (sub_add_cancel _ _) rfl
  }).toContinuousLinearEquiv

theorem turn_eval (r : ℝ) (p : Plane) : turn r p = (p.1 + r * p.2,p.2) := rfl

theorem turn_axis (r : ℝ) : turn r (0,1) = (r,1) := by
  simp [turn_eval]

theorem choose_turn {ι : Type*} [Finite ι] (D : ι → Plane →L[ℝ] ℝ) (hd : ∀ i, D i ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, D i (turn r (0,1)) ≠ 0 := by
  let avoid (i : ι) := -D i (0,1) / D i (1,0)
  obtain ⟨b,hb⟩ := (Set.finite_range avoid).bddAbove
  obtain ⟨r,hr⟩ := exists_gt (max b 0)
  refine ⟨r,lt_of_le_of_lt (le_max_right _ _) hr,?_⟩
  intro i he
  have decomp (x y : ℝ) :
      D i (x,y) = x * D i (1,0) + y * D i (0,1) := by
    have h : ((x,y) : Plane) = x • ((1,0) : Plane) + y • ((0,1) : Plane) := by
      simp [Prod.smul_mk,Prod.mk_add_mk]
    rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [turn_axis,decomp r 1,one_mul] at he
  by_cases h : D i (1,0) = 0
  · rw [h,mul_zero,zero_add] at he
    apply hd i
    apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    rw [decomp,h,he,mul_zero,mul_zero,add_zero]
    rfl
  · have hm : avoid i = r := (div_eq_iff h).mpr (eq_neg_of_add_eq_zero_left he).symm
    have ha : avoid i ≤ b := hb (mem_range_self i)
    exact (ne_of_lt (lt_of_le_of_lt (ha.trans (le_max_left _ _)) hr)) hm

end NonlinearBKNMorphism.Subexamples.MultiSection
