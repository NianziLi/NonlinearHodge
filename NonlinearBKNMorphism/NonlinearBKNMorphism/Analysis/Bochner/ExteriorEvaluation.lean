import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Regularity of alternating forms from their evaluations

A continuous alternating form on a finite-dimensional real space is determined
by its evaluations on tuples of basis vectors. A linear left inverse to this
finite list of evaluations reconstructs the form and preserves regularity.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

omit [FiniteDimensional ℝ V] in
private theorem exterior_reconstruction (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (n : ℕ) :
    ∃ L : ((Fin n → Fin (Module.finrank ℝ V)) → ℝ) →L[ℝ] (V [⋀^Fin n]→L[ℝ] ℝ),
      ∀ α : V [⋀^Fin n]→L[ℝ] ℝ, L (fun v => α (b ∘ v)) = α := by
  let T : (V [⋀^Fin n]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin n → Fin (Module.finrank ℝ V)) → ℝ) :=
    { toFun := fun α v => α (b ∘ v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    intro α β h
    have he : α.toAlternatingMap = β.toAlternatingMap :=
      b.ext_alternating fun v _ => congrFun h v
    exact ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun he v
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨L.toContinuousLinearMap, fun α => DFunLike.congr_fun hL α⟩

/-- Differentiability of a family of alternating forms can be tested on fixed vectors. -/
theorem differentiableAt_of_exterior_eval (η : W → V [⋀^Fin n]→L[ℝ] ℝ) (x : W)
    (h : ∀ v : Fin n → V, DifferentiableAt ℝ (fun z => η z v) x) :
    DifferentiableAt ℝ η x := by
  let b := Module.finBasis ℝ V
  obtain ⟨L, hL⟩ := exterior_reconstruction b n
  let f := fun z : W => fun v : Fin n → Fin (Module.finrank ℝ V) => η z (b ∘ v)
  have hf : DifferentiableAt ℝ f x := differentiableAt_pi.mpr fun v => h (b ∘ v)
  have he : L ∘ f = η := funext fun z => hL (η z)
  rw [← he]
  exact L.differentiableAt.comp x hf

/-- The same finite list of evaluations tests every order of smoothness. -/
theorem contDiffAt_of_exterior_eval {r : WithTop ℕ∞}
    (η : W → V [⋀^Fin n]→L[ℝ] ℝ) (x : W)
    (h : ∀ v : Fin n → V, ContDiffAt ℝ r (fun z => η z v) x) :
    ContDiffAt ℝ r η x := by
  let b := Module.finBasis ℝ V
  obtain ⟨L, hL⟩ := exterior_reconstruction b n
  let f := fun z : W => fun v : Fin n → Fin (Module.finrank ℝ V) => η z (b ∘ v)
  have hf : ContDiffAt ℝ r f x := contDiffAt_pi.mpr fun v => h (b ∘ v)
  have he : L ∘ f = η := funext fun z => hL (η z)
  rw [← he]
  exact L.contDiff.contDiffAt.comp x hf

end NonlinearBKNMorphism.Bochner
