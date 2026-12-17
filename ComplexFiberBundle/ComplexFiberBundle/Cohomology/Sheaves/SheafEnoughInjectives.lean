import ComplexFiberBundle.Cohomology.Sheaves.SheafComparison
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Enough injectives for abelian sheaves on a topological space

The free abelian group on one generator separates morphisms of abelian groups.
Together with exact filtered colimits this makes abelian groups, and hence
abelian sheaves on the small site of opens, a Grothendieck abelian category.
-/

open CategoryTheory

namespace NonlinearHodge.PaperGeometry.SheafComparison

universe u

private theorem integerGroupIsSeparator : IsSeparator (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  (isSeparator_iff_faithful_coyoneda_obj _).2
    (Functor.Faithful.of_iso AddCommGrpCat.coyonedaObjIsoForget.symm)

/-- Abelian sheaves on the opens of a space have enough injectives, with
the coefficient groups in the same universe as the underlying space. -/
theorem standardEnoughInjectives (X : Type u) [TopologicalSpace X] :
    EnoughInjectives (AbSheaf.{u,u} X) := by
  letI : HasSeparator AddCommGrpCat.{u} := ⟨⟨_, integerGroupIsSeparator⟩⟩
  letI : IsGrothendieckAbelian.{u} AddCommGrpCat.{u} := {}
  letI : IsGrothendieckAbelian.{u} (AbSheaf.{u,u} X) := inferInstance
  exact IsGrothendieckAbelian.enoughInjectives.{u} (C := AbSheaf.{u,u} X)

end NonlinearHodge.PaperGeometry.SheafComparison
