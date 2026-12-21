import NonlinearBKNMorphism.Geometry.Coupling.Closed
import NonlinearBKNMorphism.Cohomology.Sections.TwoWedge
import Mathlib.Data.Fin.Parity

/-!
# Exterior product with a closed two-form

Each coefficient is expanded as a signed sum over ordered pairs.
After differentiation the terms involving the derivative of the
two-form cancel by antisymmetrization over three slots.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

namespace SignedDeletion

variable {V : Type*}

private def takeOne (v : Fin (k+1) → V) (f : V → (Fin k → V) → ℝ) : ℝ :=
  ∑ i, (-1 : ℝ) ^ i.val * f (v i) (v ∘ i.succAbove)

private def takeTwo (v : Fin (k+2) → V) (f : V → V → (Fin k → V) → ℝ) : ℝ :=
  takeOne v fun a y => takeOne y (f a)

private def takeThree (v : Fin (k+3) → V) (f : V → V → V → (Fin k → V) → ℝ) : ℝ :=
  takeOne v fun a y => takeTwo y (f a)

/-- Interchanging successive choices leaves the ordered complement unchanged
and reverses its cofactor sign. -/
private theorem takeTwo_swap (v : Fin (k+2) → V) (f : V → V → (Fin k → V) → ℝ) :
    takeTwo v (fun a b w => f b a w) = -takeTwo v f := by
  let I := Fin (k+2) × Fin (k+1)
  let r : I → I := fun p => (p.1.succAbove p.2, p.2.predAbove p.1)
  have hr : Function.Involutive r := by
    rintro ⟨i,j⟩
    simp only [r, Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  let e : I ≃ I := ⟨r,r,hr,hr⟩
  simp only [takeTwo, takeOne, Finset.mul_sum, ← Fintype.sum_prod_type',
    ← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv e
  rintro ⟨i,j⟩
  have h : (v ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
      (v ∘ i.succAbove) ∘ j.succAbove := by
    funext u
    simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
  have hi : (e (i,j)).1 = i.succAbove j := rfl
  have hj : (e (i,j)).2 = j.predAbove i := rfl
  rw [hi, hj]
  rw [h]
  simp only [Function.comp_apply, Fin.succAbove_succAbove_predAbove, ← mul_assoc,
    ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove, neg_mul, neg_neg]

private theorem swap_left (v : Fin (k+3) → V) (f : V → V → V → (Fin k → V) → ℝ) :
    takeThree v (fun a b c w => f b a c w) = -takeThree v f :=
  takeTwo_swap v (fun a b y => takeOne y (f a b))

private theorem swap_right (v : Fin (k+3) → V) (f : V → V → V → (Fin k → V) → ℝ) :
    takeThree v (fun a b c w => f a c b w) = -takeThree v f := by
  unfold takeThree
  simp only [takeOne, takeTwo_swap, mul_neg, Finset.sum_neg_distrib]

private theorem rotate (v : Fin (k+3) → V) (f : V → V → V → (Fin k → V) → ℝ) :
    takeThree v (fun a b c w => f c a b w) = takeThree v f := by
  have h := swap_right v (fun a b c w => f b a c w)
  rw [h, swap_left, neg_neg]

private theorem rotate' (v : Fin (k+3) → V) (f : V → V → V → (Fin k → V) → ℝ) :
    takeThree v (fun a b c w => f b c a w) = takeThree v f := by
  have h := swap_left v (fun a b c w => f a c b w)
  rw [h, swap_right, neg_neg]

private theorem alt_zero (v : Fin (k+3) → V) (f : V → V → V → (Fin k → V) → ℝ)
    (h : ∀ a b c w, f a b c w - f b a c w + f c a b w = 0) :
    takeThree v f = 0 := by
  have e : takeThree v f - takeThree v (fun a b c w => f b a c w) +
      takeThree v (fun a b c w => f c a b w) = 0 := by
    simp only [takeThree, takeTwo, takeOne, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← mul_sub, ← mul_add, h, mul_zero, Finset.sum_const_zero]
  rw [swap_left v f, rotate v f] at e
  linarith

private theorem takeThree_add (v : Fin (k+3) → V) (f g : V → V → V → (Fin k → V) → ℝ) :
    takeThree v (fun a b c w => f a b c w + g a b c w) = takeThree v f + takeThree v g := by
  simp only [takeThree, takeTwo, takeOne, mul_add, Finset.sum_add_distrib]

variable {x : E}

private theorem derivative (v : Fin (k+1) → V)
    (f : E → V → (Fin k → V) → ℝ)
    (hf : ∀ a w, DifferentiableAt ℝ (fun y => f y a w) x) :
    DifferentiableAt ℝ (fun y => takeOne v (f y)) x ∧
      ∀ d, fderiv ℝ (fun y => takeOne v (f y)) x d =
        takeOne v (fun a w => fderiv ℝ (fun y => f y a w) x d) := by
  have h (i : Fin (k+1)) : DifferentiableAt ℝ
      (fun y => (-1 : ℝ)^i.val * f y (v i) (v ∘ i.succAbove)) x :=
    (hf _ _).const_mul _
  unfold takeOne
  refine ⟨DifferentiableAt.fun_sum (fun i _ => h i), fun d => ?_⟩
  rw [fderiv_fun_sum (fun i _ => h i), sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul (hf _ _), smul_apply, smul_eq_mul]

private theorem derivative_two (v : Fin (k+2) → V)
    (f : E → V → V → (Fin k → V) → ℝ)
    (hf : ∀ a b w, DifferentiableAt ℝ (fun y => f y a b w) x) (d : E) :
    fderiv ℝ (fun y => takeTwo v (f y)) x d =
      takeTwo v (fun a b w => fderiv ℝ (fun y => f y a b w) x d) := by
  have h (a : V) (w : Fin (k+1) → V) := derivative w (fun y => f y a) (hf a)
  have r := (derivative v (fun y a w => takeOne w (f y a)) (fun a w => (h a w).1)).2 d
  refine r.trans ?_
  exact congrArg (takeOne v) (funext fun a => funext fun w => (h a w).2 d)

private theorem exterior {σ : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hσ : DifferentiableAt ℝ σ x) (v : Fin (k+1) → E) :
    extDeriv σ x v = takeOne v (fun d w => fderiv ℝ (fun y => σ y w) x d) := by
  rw [extDeriv_apply hσ, takeOne]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

variable {α : E → TwoForm E} {σ : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hα : DifferentiableAt ℝ α x) (hσ : DifferentiableAt ℝ σ x)

include hα hσ in
/-- The terms differentiating the two-form vanish by the alternating
three-direction equation. Moving the derivative across the first two
slots in the remaining terms introduces no sign. -/
private theorem formula {φ : E → E [⋀^Fin (k+2)]→L[ℝ] ℝ}
    (hc : extDeriv α x = 0) (hφ : DifferentiableAt ℝ φ x)
    (he : ∀ y v, φ y v = takeTwo v (fun a b w => 2⁻¹ * (α y ![a,b] * σ y w)))
    (v : Fin (k+3) → E) :
    extDeriv φ x v = takeTwo v (fun a b w => 2⁻¹ * (α x ![a,b] * extDeriv σ x w)) := by
  let f (y a b : E) (w : Fin k → E) := (2 : ℝ)⁻¹ * (α y ![a,b] * σ y w)
  let F (a b c : E) (w : Fin k → E) :=
    (2 : ℝ)⁻¹ * (fderiv ℝ (fun y => α y ![b,c]) x a * σ x w)
  let G (a b c : E) (w : Fin k → E) :=
    (2 : ℝ)⁻¹ * (α x ![a,b] * fderiv ℝ (fun y => σ y w) x c)
  have hf (a b : E) (w : Fin k → E) : DifferentiableAt ℝ (fun y => f y a b w) x :=
    ((hα.continuousAlternatingMap_apply_const ![a,b]).mul
      (hσ.continuousAlternatingMap_apply_const w)).const_mul _
  have hdf (a b c : E) (w : Fin k → E) :
      fderiv ℝ (fun y => f y b c w) x a = F a b c w + G b c a w := by
    have h := hα.continuousAlternatingMap_apply_const ![b,c]
    have k := hσ.continuousAlternatingMap_apply_const w
    dsimp only [f, F, G]
    rw [fderiv_const_mul (h.fun_mul k), fderiv_fun_mul h k]
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  have hF : takeThree v F = 0 := by
    apply alt_zero
    intro a b c w
    have d : extDeriv α x ![a,b,c] = (0 : ℝ) := by rw [hc]; rfl
    rw [extDeriv_constant_triple x hα] at d
    dsimp only [F]
    rw [← mul_sub, ← mul_add, ← sub_mul, ← add_mul, d, zero_mul, mul_zero]
  calc
    extDeriv φ x v = takeThree v (fun a b c w => F a b c w + G b c a w) := by
      rw [exterior hφ]
      apply congrArg (takeOne v)
      funext a y
      have eq : (fun z => φ z y) = (fun z => takeTwo y (f z)) := funext fun z => he z y
      rw [eq, derivative_two _ f hf]
      exact congrArg (takeTwo y) (funext fun b => funext fun c => funext fun w => hdf a b c w)
    _ = takeThree v G := by
      rw [takeThree_add v F (fun a b c w => G b c a w), hF, zero_add, rotate' v G]
    _ = _ := by
      change takeTwo v (fun a b u => takeOne u (G a b)) = _
      apply congrArg (takeTwo v)
      funext a b u
      rw [exterior hσ]
      simp only [takeOne, Finset.mul_sum, G]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

end SignedDeletion

open SignedDeletion

private theorem twoWedge_signed (α : TwoForm E) (σ : E [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin (k+2) → E) :
    twoWedge α σ v = takeTwo v (fun a b w => 2⁻¹ * (α ![a,b] * σ w)) := by
  simp only [twoWedge_apply, takeTwo, takeOne, Finset.mul_sum, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Exterior multiplication by a closed two-form commutes with the
exterior derivative at every point of differentiability. -/
theorem extDeriv_twoWedge {α : E → TwoForm E} {σ : E → E [⋀^Fin k]→L[ℝ] ℝ} {x : E}
    (hα : DifferentiableAt ℝ α x) (hσ : DifferentiableAt ℝ σ x) (hc : extDeriv α x = 0) :
    extDeriv (fun y => twoWedge (α y) (σ y)) x = twoWedge (α x) (extDeriv σ x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [twoWedge_signed]
  exact formula hα hσ hc (differentiableAt_twoWedge hα hσ)
    (fun y => twoWedge_signed (α y) (σ y)) v

end NonlinearBKNMorphism.Bochner
