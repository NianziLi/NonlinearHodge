import NonlinearBKNMorphism.Geometry.HarmonicMetric.EllipticMultipliers
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModifiedLattice
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Jump in the dimension of holomorphic trace-free endomorphisms

On the square elliptic universal cover, an endomorphism with trace
zero has independent entries p,q,r, with fourth entry −p. Conjugation
by the diagonal monodromy scales them by 1, u, and u⁻¹. We compute
the complex dimension of the space satisfying these descent equations
on the real path of elementary modifications.
-/

noncomputable section
open Complex

namespace NonlinearBKNMorphism.Polarized.Jumping.Lattice

def weights (u : ℂ) : Fin 3 → ℂ := ![1,u,u⁻¹]

/-- Descent equations for the entries of [[p,q],[r,−p]]. -/
def traceFree (u : ℂ) : Submodule ℂ (ℂ → Fin 3 → ℂ) where
  carrier := {f | ∀ i, Differentiable ℂ (fun z => f z i) ∧
    (∀ z, f (z+1) i = weights u i * f z i) ∧ (∀ z, f (z+I) i = f z i)}
  zero_mem' := by
    intro i
    exact ⟨differentiable_const _,by simp,by simp⟩
  add_mem' := by
    intro f g hf hg i
    refine ⟨(hf i).1.add (hg i).1,fun z => ?_,fun z => ?_⟩
    · simp only [Pi.add_apply,(hf i).2.1 z,(hg i).2.1 z,mul_add]
    · simp only [Pi.add_apply,(hf i).2.2 z,(hg i).2.2 z]
  smul_mem' := by
    intro k f hf i
    refine ⟨(hf i).1.const_smul k,fun z => ?_,fun z => ?_⟩
    · simp only [Pi.smul_apply,(hf i).2.1 z,smul_eq_mul,mul_left_comm k]
    · simp only [Pi.smul_apply,(hf i).2.2 z]

theorem weight_norm {u : ℂ} (hu : ‖u‖ = 1) (i : Fin 3) : ‖weights u i‖ = 1 := by
  fin_cases i <;> simp [weights,hu]

theorem entries_constant {u : ℂ} (hu : ‖u‖ = 1) (f : traceFree u)
    (i : Fin 3) (z : ℂ) : f.val z i = f.val 0 i :=
  constant (f.property i).1 (weight_norm hu i) (norm_one (α := ℂ))
    (f.property i).2.1 (fun w => ((f.property i).2.2 w).trans (one_mul _).symm) z 0

theorem off_diagonal {u : ℂ} (hu : ‖u‖ = 1) (hn : u ≠ 1) (f : traceFree u)
    (i : Fin 3) (hi : i ≠ 0) (z : ℂ) : f.val z i = 0 := by
  have hw : weights u i ≠ 1 := by
    fin_cases i <;> simp_all [weights]
  exact vanishes (f.property i).1 (weight_norm hu i) hw
    (f.property i).2.1 (f.property i).2.2 z

def specialEquiv : traceFree 1 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun f := f.val 0
  invFun v := ⟨fun _ => v,fun i => ⟨differentiable_const _,by
    fin_cases i <;> simp [weights],fun _ => rfl⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext z i
    exact (entries_constant (norm_one (α := ℂ)) f i z).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def generalEquiv {u : ℂ} (hu : ‖u‖ = 1) (hn : u ≠ 1) : traceFree u ≃ₗ[ℂ] ℂ where
  toFun f := f.val 0 0
  invFun x := ⟨fun _ => ![x,0,0],fun i => ⟨differentiable_const _,by
    fin_cases i <;> simp [weights],fun _ => rfl⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext z i
    by_cases hi : i = 0
    · subst i
      exact (entries_constant hu f 0 z).symm
    · change (![f.val 0 0,(0:ℂ),0] i) = f.val z i
      rw [off_diagonal hu hn f i hi z]
      fin_cases i <;> simp_all
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem jump (t : ℝ) :
    Module.finrank ℂ (traceFree (a t / b t)) = if t = 0 then 3 else 1 := by
  split
  next h =>
      subst t
      have h₀ : a 0 / b 0 = 1 := by simp [a,b,plus,minus]
      rw [ofReal_zero,h₀,specialEquiv.finrank_eq]
      simp
  next h =>
      obtain ⟨ha,hb⟩ := unitary t
      have hb' : b t ≠ 0 := norm_ne_zero_iff.mp (by simp [hb])
      have hu : ‖a t / b t‖ = 1 := by simp [ha,hb]
      have hn : a t / b t ≠ 1 :=
        mt (div_eq_one_iff_eq hb').mp (distinct (real_mem t) (by exact_mod_cast h))
      rw [(generalEquiv hu hn).finrank_eq,Module.finrank_self]

end NonlinearBKNMorphism.Polarized.Jumping.Lattice

