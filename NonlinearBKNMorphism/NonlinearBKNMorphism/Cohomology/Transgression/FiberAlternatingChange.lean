import NonlinearBKNMorphism.Cohomology.Transgression.FiberAlternating
import NonlinearBKNMorphism.Cohomology.Transgression.FiberPowerIntegral

/-!
# Vertical Jacobian of a relative form

The top vertical coefficient and every coefficient with additional
horizontal vectors transform by the same determinant. Multiplication
by the orientation sign turns that determinant into its absolute value.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {d l : ℕ}

def relativeEval (e : Module.Basis (Fin d) ℝ V) (a : Fin l → B)
    (α : (B × V) [⋀^Fin (d+l)]→L[ℝ] ℝ) : ℝ :=
  α (slots (fun j => (0,e j)) (fun i => (a i,0)))

variable (e : Module.Basis (Fin d) ℝ V) (F : B × V →L[ℝ] B × V)
    (T : V →L[ℝ] V) (hT : ∀ v, F (0,v) = (0,T v))

include hT in
theorem relativeEval_comp (a b : Fin l → B) (ha : ∀ i, (F (a i,0)).1 = b i)
    (α : (B × V) [⋀^Fin (d+l)]→L[ℝ] ℝ) :
    relativeEval e a (α.compContinuousLinearMap F) = T.det * relativeEval e b α := by
  let L := (ContinuousLinearMap.inr ℝ B V).toLinearMap
  have he : F ∘ (fun j => (0,e j)) = L ∘ T.toLinearMap ∘ e :=
    funext fun i => hT (e i)
  unfold relativeEval
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, slots_comp, he]
  have h := slots_det e L α.toAlternatingMap (F ∘ (fun i => (a i,0))) T.toLinearMap
  refine h.trans (congrArg (_ * ·) ?_)
  apply slots_lift_congr e L α.toAlternatingMap
  intro i
  refine ⟨(F (a i,0)).2, Prod.ext ?_ ?_⟩
  · change (F (a i,0)).1 - b i = 0
    rw [ha, sub_self]
  · exact sub_zero _

private theorem sign_scale (x y : ℝ) :
    Real.sign (x * y) * x = |x| * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy),Real.sign_of_neg hy]; ring
    · simp
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy),Real.sign_of_pos hy]; ring
  · simp
  · rw [abs_of_pos hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy),Real.sign_of_neg hy]; ring
    · simp
    · rw [Real.sign_of_pos (mul_pos hx hy),Real.sign_of_pos hy]; ring

include hT in
theorem oriented_relativeEval_comp (a b : Fin l → B) (ha : ∀ i, (F (a i,0)).1 = b i)
    (O : (B × V) [⋀^Fin d]→L[ℝ] ℝ) (α : (B × V) [⋀^Fin (d+l)]→L[ℝ] ℝ) :
    Real.sign ((O.compContinuousLinearMap F) (fun j => (0,e j))) *
      relativeEval e a (α.compContinuousLinearMap F) =
    |T.det| * (Real.sign (O (fun j => (0,e j))) * relativeEval e b α) := by
  have h : (O.compContinuousLinearMap F) (fun j => (0,e j)) =
      T.det * O (fun j => (0,e j)) :=
    relativeEval_comp e F T hT (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0)
      (fun i => i.elim0) O
  rw [relativeEval_comp e F T hT a b ha, h, ← mul_assoc, sign_scale, mul_assoc]

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

