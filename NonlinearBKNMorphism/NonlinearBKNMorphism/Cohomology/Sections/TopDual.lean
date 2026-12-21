import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Perm.Fin

/-!
# Duality between vectors and forms of codimension one

A nonzero top form identifies a vector with its contraction into the first
slot. Moving the omitted basis vector to the first slot gives the sign in
the coordinate formula, including for forms of degree zero.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d n : ℕ}

/-- Two top forms transform by the same determinant. -/
theorem topForm_cross (b : Module.Basis (Fin n) ℝ E)
    (α β : E [⋀^Fin n]→L[ℝ] ℝ) (v : Fin n → E) :
    β v * α b = β b * α v := by
  have he (γ : E [⋀^Fin n]→L[ℝ] ℝ) : γ v = γ b * b.det v :=
    DFunLike.congr_fun (γ.toAlternatingMap.eq_smul_basis_det b) v
  rw [he β, he α]
  ring

variable (b : Module.Basis (Fin (d+1)) ℝ E)
    (α : E [⋀^Fin (d+1)]→L[ℝ] ℝ) (σ : E [⋀^Fin d]→L[ℝ] ℝ)

private theorem topForm_update (V : E) (i : Fin (d+1)) :
    α (Function.update (⇑b) i V) = b.coord i V * α b := by
  let A := α.toAlternatingMap
  change A (Function.update (⇑b) i V) = b.repr V i * A b
  conv_lhs => rw [← b.sum_repr V]
  rw [A.map_update_sum, Finset.sum_eq_single i]
  · rw [A.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro j _ hj
    rw [A.map_update_smul, A.map_update_self _ hj.symm, smul_zero]
  · simp

private theorem topForm_cons (V : E) (i : Fin (d+1)) :
    (-1 : ℝ) ^ i.val * α (Fin.cons V (b ∘ i.succAbove)) = b.coord i V * α b := by
  let a : Fin (d+1) → E := Fin.cons V (b ∘ i.succAbove)
  have he : a ∘ i.cycleRange = Function.update (⇑b) i V := by
    rw [show a = Fin.cons V (b ∘ i.succAbove) from rfl, Fin.cons_comp_cycleRange]
    exact Fin.insertNth_removeNth i V (⇑b)
  have hp := α.toAlternatingMap.map_perm a i.cycleRange
  rw [he, Fin.sign_cycleRange, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ] at hp
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one, smul_eq_mul] at hp
  exact hp.symm.trans (topForm_update b α V i)

/-- The signed complementary coefficients of a contraction give the coordinates
of the contracting vector times the top coefficient. -/
theorem topDual_coord (V : E) (hV : ∀ v : Fin d → E, σ v = α (Fin.cons V v))
    (i : Fin (d+1)) :
    (-1 : ℝ) ^ i.val * σ (b ∘ i.succAbove) = b.coord i V * α b := by
  rw [hV]
  exact topForm_cons b α V i

private theorem ext_complement (F G : E [⋀^Fin d]→ₗ[ℝ] ℝ)
    (h : ∀ i : Fin (d+1), F (b ∘ i.succAbove) = G (b ∘ i.succAbove)) : F = G := by
  refine b.ext_alternating fun v hv => ?_
  have hi : ∃ i, ∀ j, v j ≠ i := by
    by_contra! hn
    have hc := Fintype.card_le_of_surjective v hn
    simp at hc
  obtain ⟨i, hi⟩ := hi
  choose p hp using fun j => Fin.exists_succAbove_eq (hi j)
  have hinj : Function.Injective p := by
    intro j k hjk
    exact hv ((hp j).symm.trans ((congrArg i.succAbove hjk).trans (hp k)))
  let τ : Equiv.Perm (Fin d) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  have he : (fun j => b (v j)) = (b ∘ i.succAbove) ∘ τ :=
    funext fun j => congrArg (⇑b) (hp j).symm
  rw [he, F.map_perm, G.map_perm, h]

/-- Every form one degree below the top arises by contraction with a vector.
The given basis already witnesses finite dimensionality. -/
theorem topDual_exists (hα : α b ≠ 0) (σ : E [⋀^Fin d]→L[ℝ] ℝ) :
    ∃ V : E, ∀ v : Fin d → E, σ v = α (Fin.cons V v) := by
  let c := fun i : Fin (d+1) => (-1 : ℝ) ^ i.val * σ (b ∘ i.succAbove) / α b
  let V := b.equivFun.symm c
  have hc (i) : b.coord i V = c i := by
    rw [Module.Basis.coord_apply, ← Module.Basis.equivFun_apply]
    exact congrFun (b.equivFun.apply_symm_apply c) i
  have eq : σ.toAlternatingMap = α.toAlternatingMap.curryLeft V := by
    apply ext_complement b
    intro i
    change σ (b ∘ i.succAbove) = α (Fin.cons V (b ∘ i.succAbove))
    apply mul_left_cancel₀ (pow_ne_zero i.val (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0)))
    rw [topForm_cons, hc, show c i = _ from rfl]
    exact (div_mul_cancel₀ _ hα).symm
  exact ⟨V, fun v => DFunLike.congr_fun eq v⟩

end NonlinearBKNMorphism.Bochner
