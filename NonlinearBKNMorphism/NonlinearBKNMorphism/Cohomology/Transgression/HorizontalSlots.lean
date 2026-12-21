import NonlinearBKNMorphism.Cohomology.Transgression.FiberAlternatingChange

/-!
# Alternation in the base arguments

Evaluation on a fixed vertical basis gives an alternating form in
the remaining arguments. No regularity of the vertical basis as
a field is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open Function

variable {E : Type*} {d l : ℕ} (v : Fin d → E)

private def pos (d : ℕ) (i : Fin l) : Fin (d+l) := ⟨i.val,by omega⟩

private theorem slots_pos (a : Fin l → E) (i : Fin l) : slots v a (pos d i) = a i := by
  induction l with
  | zero => exact i.elim0
  | succ l ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (a ∘ Fin.succ) i

private theorem slots_update (a : Fin l → E) (i : Fin l) (x : E) :
    slots v (update a i x) = update (slots v a) (pos d i) x := by
  induction l with
  | zero => exact i.elim0
  | succ l ih =>
    cases i using Fin.cases with
    | zero =>
      have h : update a 0 x ∘ Fin.succ = a ∘ Fin.succ := by
        funext t
        simp [Fin.succ_ne_zero]
      change Fin.cons (update a 0 x 0) (slots v (update a 0 x ∘ Fin.succ)) =
        update (Fin.cons (α := fun _ : Fin (d+l+1) => E) (a 0) (slots v (a ∘ Fin.succ))) 0 x
      rw [h, update_self, Fin.update_cons_zero]
    | succ i =>
      change Fin.cons (update a i.succ x 0) (slots v (update a i.succ x ∘ Fin.succ)) =
        update (Fin.cons (α := fun _ : Fin (d+l+1) => E) (a 0) (slots v (a ∘ Fin.succ))) (pos d i).succ x
      rw [update_of_ne (Fin.succ_ne_zero i).symm, update_comp_eq_of_injective a
        (Fin.succ_injective l) i x, ih, Fin.cons_update]

variable [AddCommGroup E] [Module ℝ E]

private def finEq (n : ℕ) : DecidableEq (Fin n) := inferInstance

def horizontalSlots (α : E [⋀^Fin (d+l)]→ₗ[ℝ] ℝ) : E [⋀^Fin l]→ₗ[ℝ] ℝ where
  toFun a := α (slots v a)
  map_update_add' := by
    intro D a i x y
    obtain rfl : D = finEq l := Subsingleton.elim _ _
    unfold finEq
    simp only [slots_update, AlternatingMap.map_update_add]
  map_update_smul' := by
    intro D a i r x
    obtain rfl : D = finEq l := Subsingleton.elim _ _
    unfold finEq
    simp only [slots_update, AlternatingMap.map_update_smul]
    rfl
  map_eq_zero_of_eq' := by
    intro a i j h he
    apply α.map_eq_zero_of_eq _ (i := pos d i) (j := pos d j)
    · rwa [slots_pos,slots_pos]
    · exact fun hij => he (Fin.ext (congrArg (Fin.val (n := d+l)) hij))

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def horizontalPart (e : Module.Basis (Fin d) ℝ V)
    (α : (B × V) [⋀^Fin (d+l)]→L[ℝ] ℝ) : B [⋀^Fin l]→ₗ[ℝ] ℝ :=
  (horizontalSlots (fun j => (0,e j)) α.toAlternatingMap).compLinearMap
    (ContinuousLinearMap.inl ℝ B V).toLinearMap

theorem horizontalPart_apply (e : Module.Basis (Fin d) ℝ V)
    (α : (B × V) [⋀^Fin (d+l)]→L[ℝ] ℝ) (a : Fin l → B) :
    horizontalPart e α a = relativeEval e a α := rfl

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

