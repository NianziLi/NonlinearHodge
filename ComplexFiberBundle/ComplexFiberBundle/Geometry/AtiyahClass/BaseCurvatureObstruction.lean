import ComplexFiberBundle.Cohomology.Sheaves.TangentSheafExactness
import Mathlib.Topology.Sheaves.Functors

/-! # The obstruction on the base of a locally holomorphically split fibration

The coefficient sheaf here is the actual pushforward of the holomorphic Hom
coefficient sheaf. The usual projection formula identifies it with
the base cotangent tensored with the direct image of the vertical tangent.
-/

noncomputable section
open CategoryTheory Opposite TopologicalSpace

namespace NonlinearHodge.PaperGeometry.BaseObstruction

open TangentSheaves SheafComparison
universe u
variable {X S : TopCat.{u}} (f : X ⟶ S)
variable {E B : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
  {p : (x : X) → E x →ₗ[ℂ] B x} (D : HolomorphicSequence p)


def pushedSequence : ShortComplex (AbSheaf.{u,u} S) :=
  ShortComplex.mk ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map D.inclusion) ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map D.projection) (by
    ext U a
    apply Subtype.ext
    funext x
    exact LinearMap.ext fun v => (a.val x v).property)

/-- Local splittings over the base are defined on the entire inverse image
of each member of an open cover of the base. -/
structure SaturatedSplittings (I : Type*) where
  U : I → Opens S
  covers : ∀ s : S, ∃ i, s ∈ U i
  lift : (i : I) → D.ambient.sections ((Opens.map f).obj (U i))
  right : ∀ i (x : (Opens.map f).obj (U i)), (p x).comp ((lift i).val x) = LinearMap.id

variable {I : Type*} (L : SaturatedSplittings f D I)
variable (comp : ∀ (V : Opens X) (a : D.ambient.sections V) (b : D.base.sections V),
    D.ambient.pred (fun x => (a.val x).comp (b.val x)))

include L comp in
/-- Applying direct image preserves exactness for this sequence, using the
local splittings over base opens to prove local surjectivity. -/
theorem pushed_shortExact : (pushedSequence f D).ShortExact := by
  apply TangentSheafExactness.shortExact_of_local_lifts
  · intro V
    exact D.inclusion_injective ((Opens.map f).obj V)
  · intro V
    exact D.exact_on_sections ((Opens.map f).obj V)
  · intro V q s hs
    obtain ⟨i, hi⟩ := L.covers s
    let W := L.U i ⊓ V
    let j : W ⟶ V := homOfLE inf_le_right
    let k : W ⟶ L.U i := homOfLE inf_le_left
    let a := D.ambient.presheaf.map ((Opens.map f).map k).op (L.lift i)
    let b := D.base.presheaf.map ((Opens.map f).map j).op q
    let t : D.ambient.sections ((Opens.map f).obj W) := ⟨fun x => (a.val x).comp (b.val x), comp _ a b⟩
    refine ⟨W, j, ⟨t, ?_⟩, ⟨hi, hs⟩⟩
    apply Subtype.ext
    funext x
    change (p x).comp (((L.lift i).val (((Opens.map f).map k) x)).comp (b.val x)) = b.val x
    rw [← LinearMap.comp_assoc]
    exact (congrArg (fun t => t.comp (b.val x)) (L.right i (((Opens.map f).map k) x))).trans
      (LinearMap.id_comp _)

local instance : HasExt.{u+1} (AbSheaf.{u,u} S) := standardHasExt S

/-- The identity connecting class of the pushed tangent Hom sequence,
living in sheaf cohomology on the base. -/
def obstruction : Sheaf.H.{u+1} ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj D.coefficient.sheaf) 1 :=
  boundaryOfSection.{u,u,u+1} (X := S) (S := pushedSequence f D) (pushed_shortExact f D L comp) D.identity

/-- Global holomorphic splittings are precisely the zero locus of this
base obstruction. -/
theorem obstruction_zero_iff :
    obstruction f D L comp = 0 ↔ D.HasGlobalSplitting := by
  exact (boundary_eq_zero_iff_lift_section.{u,u,u+1} (X := S) (S := pushedSequence f D) (pushed_shortExact f D L comp) D.identity).trans
    D.identity_lifts_iff

end NonlinearHodge.PaperGeometry.BaseObstruction
