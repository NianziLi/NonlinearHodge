import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Weighted transformations of a finite-dimensional section space

The weighted pullback acts injectively on functions, hence bijectively
on the invariant finite-dimensional subspace. Its dual acts on point
evaluations. In the dual basis this is the desired matrix action.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

theorem section_matrix {X : Type*} {J : Type} [Fintype J]
    {S : Submodule ℂ (X → ℂ)} (b : Module.Basis J ℂ S)
    (g : X → X) (hg : Function.Surjective g)
    (a : X → ℂ) (ha : ∀ x, a x ≠ 0)
    (hs : ∀ s ∈ S, (fun x => a x * s (g x)) ∈ S) :
    ∃ R : (J → ℂ) ≃ₗ[ℂ] (J → ℂ),
      ∀ x, R (fun j => (b j).val x) = a x • (fun j => (b j).val (g x)) := by
  classical
  let T : S →ₗ[ℂ] S := {
    toFun s := ⟨fun x => a x * s.val (g x),hs _ s.property⟩
    map_add' s t := Subtype.ext (funext fun x => mul_add _ _ _)
    map_smul' z s := Subtype.ext (funext fun x => mul_left_comm (a x) z (s.val (g x))) }
  have hi : Function.Injective T := by
    intro s t h
    apply Subtype.ext
    funext y
    obtain ⟨x,rfl⟩ := hg y
    exact mul_left_cancel₀ (ha x) (congrFun (congrArg Subtype.val h) x)
  let _ : FiniteDimensional ℂ S :=
    FiniteDimensional.of_injective b.equivFun.toLinearMap b.equivFun.injective
  let L := LinearEquiv.ofInjectiveEndo T hi
  let B := b.dualBasis.equivFun
  refine ⟨(B.symm.trans L.dualMap).trans B,fun x => ?_⟩
  let ev : Module.Dual ℂ S := (LinearMap.proj x).comp S.subtype
  have he : B ev = fun j => (b j).val x := by
    funext j
    exact b.dualBasis_equivFun ev j
  rw [← he,LinearEquiv.trans_apply,LinearEquiv.trans_apply,B.symm_apply_apply]
  funext j
  exact b.dualBasis_equivFun (L.dualMap ev) j

end NonlinearBKNMorphism.ProjectiveMonodromy

