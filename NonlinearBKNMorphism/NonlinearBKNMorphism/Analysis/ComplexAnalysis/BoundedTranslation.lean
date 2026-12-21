import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Complex.Basic

/-! # Translation on bounded continuous functions on the complex line -/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open scoped BoundedContinuousFunction

variable {B : Type*} [NormedAddCommGroup B]

/-- Translation by a vector in the underlying real plane. -/
def translateBounded (h : ℂ) (f : ℂ →ᵇ B) : ℂ →ᵇ B :=
  f.compContinuous ⟨fun z => z + h, continuous_id.add continuous_const⟩

@[simp] theorem translateBounded_apply (h : ℂ) (f : ℂ →ᵇ B) (z : ℂ) :
    translateBounded h f z = f (z + h) := rfl

@[simp] theorem norm_translateBounded (h : ℂ) (f : ℂ →ᵇ B) : ‖translateBounded h f‖ = ‖f‖ := by
  refine le_antisymm (f.norm_compContinuous_le _) ?_
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro z
  simpa only [translateBounded_apply, sub_add_cancel] using
    (translateBounded h f).norm_coe_le_norm (z - h)

@[simp] theorem translateBounded_zero (f : ℂ →ᵇ B) : translateBounded 0 f = f := by
  ext z
  simp

theorem translateBounded_add (h k : ℂ) (f : ℂ →ᵇ B) :
    translateBounded (h + k) f = translateBounded h (translateBounded k f) := by
  ext z
  simp [add_assoc]

end NonlinearBKNMorphism.Dolbeault
