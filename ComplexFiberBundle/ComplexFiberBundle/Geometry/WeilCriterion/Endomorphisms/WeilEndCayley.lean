import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilEndomorphisms
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Cayley–Hamilton for an endomorphism in local frames -/

noncomputable section

open TopologicalSpace Polynomial

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] (A : Bundle O V)

/-- Cayley–Hamilton applied fiberwise gives an equation in the global
algebra as soon as the characteristic polynomial is constant. -/
theorem integral_of_const_charpoly (a : EndAlgebra A)
    (h : ∃ p : ℂ[X], p.Monic ∧ ∀ i (s : (O i : Set S)), (a.val i s).toLinearMap.charpoly = p) :
    IsIntegral ℂ a := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨p,hp,?_⟩
  apply Subtype.ext
  funext i s
  let ev : EndAlgebra A →ₐ[ℂ] Module.End ℂ V :=
    { toFun := fun b => (b.val i s).toLinearMap
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  apply ContinuousLinearMap.coe_injective
  change ev (aeval a p) = ev 0
  rw [map_zero, ← aeval_algHom_apply, ← e i s]
  exact LinearMap.aeval_self_charpoly (ev a)

end NonlinearHodge.PaperGeometry.Weil.Remak
