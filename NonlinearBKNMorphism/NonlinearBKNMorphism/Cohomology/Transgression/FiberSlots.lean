import Mathlib.Data.Fin.Tuple.Basic

/-!
# Horizontal arguments followed by vertical arguments
-/

namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

/-- Prepend the varying arguments to the fixed vertical tuple. -/
def slots {E : Type*} {d : ℕ} (v : Fin d → E) : {r : ℕ} → (Fin r → E) → Fin (d+r) → E
  | 0, _ => v
  | r+1, a => Fin.cons (a 0) (slots v (r := r) (a ∘ Fin.succ))

variable {E : Type*} {d r : ℕ}

theorem slots_zero (v : Fin d → E) (a : Fin (r+1) → E) : slots v a 0 = a 0 := by
  rw [slots, Fin.cons_zero]

theorem slots_succ (v : Fin d → E) (a : Fin (r+1) → E) (i : Fin (d+r)) :
    slots v a i.succ = slots v (a ∘ Fin.succ) i := by
  rw [slots, Fin.cons_succ]

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

