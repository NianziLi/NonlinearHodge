import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import ComplexFiberBundle.Cohomology.TensorProducts.TensorLocalCriterion
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! # The tensor product of sheaves of modules via the sheafified presheaf tensor

A contraction whose maps on sections are locally bijective identifies its target
with the sheafification of the sectionwise tensor product.  The isomorphism is
linear over the given sheaf of rings.
-/

noncomputable section

open CategoryTheory

namespace NonlinearHodge.PaperGeometry.TensorSheafification

universe u v w t

/-- On the site of opens the forgetful functor from abelian groups preserves
sheafification. Mathlib's general concrete-category instance uses the concrete
category structure on types, now available globally. -/
instance opensLocallyBijective (X : Type u) [TopologicalSpace X] :
    (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  let : (Opens.grothendieckTopology X).PreservesSheafification (forget AddCommGrpCat.{u}) :=
    GrothendieckTopology.instPreservesSheafification _ _
  infer_instance

variable {C : Type t} [Category.{w} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {P : PresheafOfModules.{v} R.obj} {H : SheafOfModules.{v} R}
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasSheafify J AddCommGrpCat.{v}]

/-- Sheafifying a locally bijective map to a sheaf of modules. -/
def isoOfLocallyBijective (η : P ⟶ H.val)
    [PresheafOfModules.IsLocallyInjective J η] [PresheafOfModules.IsLocallySurjective J η] :
    (PresheafOfModules.sheafification (𝟙 R.obj)).obj P ≅ H := by
  let η' : P ⟶ (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj ((SheafOfModules.forget R).obj H) :=
    PresheafOfModules.homMk ((PresheafOfModules.toPresheaf _).map η)
      (fun X r x => (η.app X).hom.map_smul r x)
  let lift := (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).symm η'
  haveI : IsIso ((presheafToSheaf J AddCommGrpCat).map
      ((PresheafOfModules.toPresheaf _).map η)) :=
    (J.W_iff_isIso_map_of_adjunction (sheafificationAdjunction J AddCommGrpCat) _).1
      (J.W_of_isLocallyBijective _)
  haveI : IsIso ((SheafOfModules.toSheaf R).map lift) := by
    dsimp only [lift]
    erw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm, Adjunction.homEquiv_counit]
    exact IsIso.comp_isIso' this
      (isIso_sheafificationAdjunction_counit ((SheafOfModules.toSheaf R).obj H))
  letI := isIso_of_reflects_iso lift (SheafOfModules.toSheaf R)
  exact asIso lift

/-- The isomorphism sends the germ of a presheaf section to the germ of its
image under the supplied contraction. -/
theorem isoOfLocallyBijective_fac (η : P ⟶ H.val)
    [PresheafOfModules.IsLocallyInjective J η] [PresheafOfModules.IsLocallySurjective J η] :
    CategoryTheory.toSheafify J P.presheaf ≫
      (PresheafOfModules.toPresheaf R.obj).map (isoOfLocallyBijective η).hom.val =
    (PresheafOfModules.toPresheaf R.obj).map η := by
  rw [← PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def (𝟙 R.obj)]
  simp only [isoOfLocallyBijective, asIso_hom, Equiv.apply_symm_apply]
  rfl

variable {A : Cᵒᵖ ⥤ CommRingCat.{u}}
  (hA : Presheaf.IsSheaf J (A ⋙ forget₂ CommRingCat RingCat))

/-- The structure sheaf of a ringed site with the commutativity bundled separately. -/
abbrev ringSheaf : Sheaf J RingCat.{u} := ⟨A ⋙ forget₂ _ _, hA⟩

variable (F G : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))

/-- The sheaf tensor is the sheafification of the sectionwise module tensor. -/
abbrev tensorSheaf [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify J AddCommGrpCat.{u}] :
    SheafOfModules.{u} (ringSheaf hA) :=
  (PresheafOfModules.sheafification (𝟙 (ringSheaf hA).obj)).obj
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj F G)

/-- A bilinear contraction on sections, bundled as a morphism from the presheaf
tensor, identifies the target with the tensor of sheaves when it is locally bijective. -/
def tensorIso [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify J AddCommGrpCat.{u}]
    (K : SheafOfModules.{u} (ringSheaf hA))
    (η : PresheafOfModulesOfCommRing.Monoidal.tensorObj F G ⟶ K.val)
    [PresheafOfModules.IsLocallyInjective J η] [PresheafOfModules.IsLocallySurjective J η] :
    tensorSheaf hA F G ≅ K :=
  isoOfLocallyBijective η

section OpenCover

open TopologicalSpace Opposite

variable {X : TopCat.{u}} {ι : Type*} (U : CoverDolbeault.OpenCover X ι)
  {A₁ : (Opens X)ᵒᵖ ⥤ CommRingCat.{u}}
  (h₁ : Presheaf.IsSheaf (Opens.grothendieckTopology X) (A₁ ⋙ forget₂ _ RingCat))
  (F₁ G₁ : PresheafOfModules.{u} (A₁ ⋙ forget₂ _ RingCat))


/-- A tensor contraction which is a sectionwise isomorphism on every subopen of
a trivializing cover identifies the sheafified tensor product with its target. -/
def tensorIsoOfCover (K : SheafOfModules.{u} (ringSheaf h₁))
    (η : PresheafOfModulesOfCommRing.Monoidal.tensorObj F₁ G₁ ⟶ K.val)
    (hη : ∀ i (O : Opens X), O ≤ U.U i → Function.Bijective (η.app (op O))) :
    tensorSheaf h₁ F₁ G₁ ≅ K := by
  have h := TensorLocalCriterion.locallyBijective_of_cover U
    ((PresheafOfModules.toPresheaf _).map η) hη
  letI : PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X) η := h.1
  letI : PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X) η := h.2
  exact tensorIso h₁ F₁ G₁ K η

end OpenCover

end NonlinearHodge.PaperGeometry.TensorSheafification
