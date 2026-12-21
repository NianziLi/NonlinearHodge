import NonlinearBKNMorphism.Cohomology.Transgression.FiberSlots
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Change of lifts and of vertical basis

An alternating form evaluated after inserting a complete vertical
basis is insensitive to a vertical change of any remaining argument.
A change of the vertical basis contributes its determinant.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] {d r : ℕ}

omit [AddCommGroup E] [Module ℝ E] in
private theorem slots_mem (v : Fin d → E) (a : Fin r → E) (i : Fin d) :
    ∃ j, slots v a j = v i := by
  induction r with
  | zero => exact ⟨i,rfl⟩
  | succ r ih =>
    obtain ⟨j,h⟩ := ih (a ∘ Fin.succ)
    exact ⟨j.succ,h⟩

omit [AddCommGroup E] [Module ℝ E] in
theorem slots_comp {F : Type*} (L : E → F) (v : Fin d → E) (a : Fin r → E) :
    L ∘ slots v a = slots (L ∘ v) (L ∘ a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ih (a ∘ Fin.succ)) i

variable (e : Module.Basis (Fin d) ℝ V) (L : V →ₗ[ℝ] E)

private theorem slots_zero_vertical (α : E [⋀^Fin (d+r+1)]→ₗ[ℝ] ℝ)
    (a : Fin r → E) (z : V) :
    α.curryLeft (L z) (slots (L ∘ e) a) = 0 := by
  let u : V →ₗ[ℝ] ℝ := {
    toFun v := α.curryLeft (L v) (slots (L ∘ e) a)
    map_add' v w := by rw [map_add, map_add]; rfl
    map_smul' t v := by rw [map_smul, map_smul]; rfl }
  have hu : u = 0 := by
    apply e.ext
    intro i
    obtain ⟨j,hj⟩ := slots_mem (L ∘ e) a i
    exact α.map_eq_zero_of_eq (Fin.cons (L (e i)) (slots (L ∘ e) a))
      (i := 0) (j := j.succ) hj.symm (Fin.succ_ne_zero _).symm
  exact DFunLike.congr_fun hu z

theorem slots_lift_congr (α : E [⋀^Fin (d+r)]→ₗ[ℝ] ℝ)
    (a b : Fin r → E) (h : ∀ i, ∃ z, a i - b i = L z) :
    α (slots (L ∘ e) a) = α (slots (L ∘ e) b) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have ht := ih (α.curryLeft (a 0)) (a ∘ Fin.succ) (b ∘ Fin.succ)
      (fun i => h i.succ)
    refine ht.trans ?_
    change α.curryLeft (a 0) _ = α.curryLeft (b 0) (slots (L ∘ e) (b ∘ Fin.succ))
    obtain ⟨z,hz⟩ := h 0
    rw [← sub_eq_zero, ← sub_apply, ← map_sub, hz]
    exact slots_zero_vertical e L α (b ∘ Fin.succ) z

theorem slots_det (α : E [⋀^Fin (d+r)]→ₗ[ℝ] ℝ) (a : Fin r → E) (T : V →ₗ[ℝ] V) :
    α (slots (L ∘ T ∘ e) a) = LinearMap.det T * α (slots (L ∘ e) a) := by
  induction r with
  | zero =>
    let β := α.compLinearMap L
    have h : β (T ∘ e) = β e * e.det (T ∘ e) :=
      DFunLike.congr_fun (β.eq_smul_basis_det e) _
    rw [e.det_comp, e.det_self, mul_one, mul_comm] at h
    exact h
  | succ r ih => exact ih (α.curryLeft (a 0)) (a ∘ Fin.succ)

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

