import NonlinearBKNMorphism.Geometry.WeilCriterion.Representations.WeilCoveringGroup
import NonlinearBKNMorphism.Geometry.Coverings.UniversalDeck
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Naturality of the universal covering group interpretation -/

noncomputable section

open Topology CategoryTheory ContinuousMonoidHom

namespace NonlinearHodge.PaperGeometry.Weil

open Suspension

universe u
variable {U G V H : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Lift a continuous group homomorphism to covering groups, choosing
the identity. Multiplicativity follows from uniqueness of continuous
lifts on the product of the simply connected source with itself. -/
def liftCoveringHom [SimplyConnectedSpace U] [LocallyPathConnectedSpace G]
    (p : U →* G) (cover : IsCoveringMap p)
    (q : V →* H) (cover' : IsCoveringMap q) (φ : G →ₜ* H) :
    {ψ : U →ₜ* V // ∀ u, q (ψ u) = φ (p u)} := by
  letI : LocallyPathConnectedSpace U := locPathConnected_of_covering cover
  let f : C(U,H) := φ.toContinuousMap.comp ⟨p,cover.continuous⟩
  have h1 : q 1 = f 1 := by
    change q 1 = φ (p 1)
    rw [map_one,map_one,map_one]
  let ex := cover'.existsUnique_continuousMap_lifts f 1 1 h1
  let L := ex.choose
  have oneL : L 1 = 1 := ex.choose_spec.1.1
  have lifts (u : U) : q (L u) = φ (p u) :=
    congrFun ex.choose_spec.1.2 u
  have lhs : Continuous (fun w : U × U => L (w.1 * w.2)) :=
    L.continuous.comp (continuous_fst.mul continuous_snd)
  have rhs : Continuous (fun w : U × U => L w.1 * L w.2) :=
    (L.continuous.comp continuous_fst).mul (L.continuous.comp continuous_snd)
  have eq : q ∘ (fun w : U × U => L (w.1 * w.2)) = q ∘ (fun w : U × U => L w.1 * L w.2) := by
    funext w
    change q (L (w.1 * w.2)) = q (L w.1 * L w.2)
    rw [lifts,map_mul,map_mul,map_mul,lifts,lifts]
  have mulL := cover'.eq_of_comp_eq lhs rhs eq (1,1) (by simp [oneL])
  let ψ : U →ₜ* V :=
    { toFun := L
      map_one' := oneL
      map_mul' := fun a b => congrFun mulL (a,b)
      continuous_toFun := L.continuous }
  exact ⟨ψ,lifts⟩

/-- A homomorphism of covering groups restricts to a homomorphism of their kernels. -/
def coveringKernelHom (p : U →* G) (q : V →* H) (φ : G →ₜ* H) (ψ : U →ₜ* V)
    (h : ∀ u, q (ψ u) = φ (p u)) : p.ker →* q.ker :=
  (ψ.toMonoidHom.comp p.ker.subtype).codRestrict q.ker (by
    intro u
    change q (ψ u.val) = 1
    rw [h,show p u.val = 1 from u.property,map_one])

attribute [local instance] Path.Homotopic.setoid

/-- The homomorphism on based fundamental groups in the two covering
models. The next theorem identifies its value on every based loop. -/
def fundamentalGroupHomOfCovers [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (p : U →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (q : V →* H) (cover' : IsCoveringMap q) (onto' : Function.Surjective q)
    (φ : G →ₜ* H) (ψ : U →ₜ* V) (h : ∀ u, q (ψ u) = φ (p u)) :
    FundamentalGroup G (1 : G) →* FundamentalGroup H (1 : H) :=
  (fundamentalGroupEquivCoverKernel q cover' onto').symm.toMonoidHom.comp
    ((coveringKernelHom p q φ ψ h).comp (fundamentalGroupEquivCoverKernel p cover onto).toMonoidHom)

/-- On a based loop the homomorphism induced through the covers is
exactly the path obtained by applying the underlying continuous map. -/
theorem fundamentalGroupHomOfCovers_fromPath [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (p : U →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (q : V →* H) (cover' : IsCoveringMap q) (onto' : Function.Surjective q)
    (φ : G →ₜ* H) (ψ : U →ₜ* V) (h : ∀ u, q (ψ u) = φ (p u))
    (γ : Path (1 : G) 1) :
    fundamentalGroupHomOfCovers p cover onto q cover' onto' φ ψ h
      (FundamentalGroup.fromPath (X := TopCat.of G) (x := 1) ⟦γ⟧) =
    FundamentalGroup.fromPath (X := TopCat.of H) (x := 1)
      ⟦(γ.map φ.continuous).cast (map_one φ).symm (map_one φ).symm⟧ := by
  let g : Path (1 : H) 1 := (γ.map φ.continuous).cast (map_one φ).symm (map_one φ).symm
  let a : CoverFiber p 1 := ⟨1,p.map_one⟩
  let a' : CoverFiber q 1 := ⟨1,q.map_one⟩
  let η := ((coverLift cover γ a).map ψ.continuous).cast (map_one ψ).symm rfl
  have hη : ∀ t, q (η t) = g t := by
    intro t
    change q (ψ (coverLift cover γ a t)) = φ (γ t)
    rw [h]
    exact congrArg φ (projects_coverLift cover γ a t)
  have endpoint := coverEndpoint_of_lift cover' g a' η hη
  apply (fundamentalGroupEquivCoverKernel q cover' onto').injective
  have hw :
      fundamentalGroupEquivCoverKernel q cover' onto'
        (fundamentalGroupHomOfCovers p cover onto q cover' onto' φ ψ h
          (FundamentalGroup.fromPath (X := TopCat.of G) (x := 1) ⟦γ⟧)) =
      coveringKernelHom p q φ ψ h
        (fundamentalGroupEquivCoverKernel p cover onto (FundamentalGroup.fromPath (X := TopCat.of G) (x := 1) ⟦γ⟧)) := by
    unfold fundamentalGroupHomOfCovers
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rw [hw]
  apply Subtype.ext
  change ψ (fundamentalGroupEquivCoverKernel p cover onto
    (FundamentalGroup.fromPath (X := TopCat.of G) (x := 1) ⟦γ⟧)).val =
    (fundamentalGroupEquivCoverKernel q cover' onto'
      (FundamentalGroup.fromPath (X := TopCat.of H) (x := 1) ⟦g⟧)).val
  rw [fundamentalGroupEquivCoverKernel_fromPath, fundamentalGroupEquivCoverKernel_fromPath,
    endpoint,map_inv]
  rfl

end NonlinearHodge.PaperGeometry.Weil
