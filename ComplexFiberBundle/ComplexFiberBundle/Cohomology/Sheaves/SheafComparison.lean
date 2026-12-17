import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# The extension class in sheaf cohomology

For an exact sequence of abelian sheaves, the connecting class of a section
is the Yoneda product of its degree-zero morphism with the degree-one class
of the sequence. In Li–Sheng's tangent sequence, apply the sheaf Hom from
the pulled back tangent bundle first, then use its identity section.

`Comparison` states a single comparison of connecting maps on all global
sections. It does not refer to a particular connection, curvature tensor,
splitting, cocycle, or identity section.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace NonlinearHodge.PaperGeometry.SheafComparison

universe u w e

variable {X : Type u} [TopologicalSpace X]

abbrev AbSheaf (X : Type u) [TopologicalSpace X] :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}

/-- In matching universes the required abelian sheafification is furnished
by mathlib's left exact sheafification theorem. -/
theorem standardSheafification (X : Type u) [TopologicalSpace X] :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := by infer_instance

/-- The ordinary enlarged-universe Ext construction is available without
an additional geometric hypothesis on the space. -/
theorem standardHasExt (X : Type u) [TopologicalSpace X] :
    HasExt.{u+1} (AbSheaf.{u,u} X) := HasExt.standard _

abbrev Sections (F : AbSheaf.{u,w} X) :=
  F.1.obj (op (⊤ : TopologicalSpace.Opens X))

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]

abbrev IntegerSheaf (X : Type u) [TopologicalSpace X]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}] : AbSheaf.{u,w} X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}).obj
    (AddCommGrpCat.of (ULift.{w} ℤ))

/-- A morphism from the constant integer sheaf is determined by the image
of 1 in the group of global sections. -/
def sectionEquiv (F : AbSheaf.{u,w} X) : (IntegerSheaf.{u,w} X ⟶ F) ≃ Sections F :=
  let adj := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{w}
    (isTerminalTop (α := TopologicalSpace.Opens X))
  (adj.homEquiv _ F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv (Sections F)).toEquiv

/-- Postcomposition of sheaf morphisms acts on their corresponding sections
by the usual map at the full open set. -/
theorem sectionEquiv_naturality {F G : AbSheaf.{u,w} X}
    (t : IntegerSheaf.{u,w} X ⟶ F) (φ : F ⟶ G) :
    sectionEquiv G (t ≫ φ) = φ.hom.app (op ⊤) (sectionEquiv F t) := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{w}
    (isTerminalTop (α := TopologicalSpace.Opens X))
  change (adj.homEquiv _ G (t ≫ φ)) (ULift.up 1) =
    φ.hom.app (op ⊤) ((adj.homEquiv _ F t) (ULift.up 1))
  rw [adj.homEquiv_naturality_right]
  rfl

variable [HasExt.{e} (AbSheaf.{u,w} X)] {S : ShortComplex (AbSheaf.{u,w} X)}

/-- The connecting class of a global section, valued in mathlib sheaf H¹. -/
def boundaryOfSection (hS : S.ShortExact) (s : Sections S.X₃) : Sheaf.H.{e} S.X₁ 1 :=
  (Ext.mk₀ ((sectionEquiv S.X₃).symm s)).comp hS.extClass (zero_add 1)

/-- Independent check on the meaning of the class. It vanishes precisely
when the global section (as a map from the integer sheaf) lifts. -/
theorem boundary_eq_zero_iff_lift (hS : S.ShortExact) (s : Sections S.X₃) :
    boundaryOfSection hS s = 0 ↔
      ∃ lift : IntegerSheaf.{u,w} X ⟶ S.X₂, lift ≫ S.g = (sectionEquiv S.X₃).symm s := by
  let t := (sectionEquiv S.X₃).symm s
  constructor
  · intro h
    change (Ext.mk₀ t).comp hS.extClass (zero_add 1) = 0 at h
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ (IntegerSheaf.{u,w} X) hS
      (Ext.mk₀ t) (zero_add 1) h
    obtain ⟨lift, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    refine ⟨lift, (Ext.mk₀_bijective _ _).injective ?_⟩
    simpa using hx
  · rintro ⟨lift, hl⟩
    change (Ext.mk₀ ((sectionEquiv S.X₃).symm s)).comp hS.extClass (zero_add 1) = 0
    rw [← hl, ← Ext.mk₀_comp_mk₀_assoc]
    simp

/-- A connecting class is zero exactly when the given section lifts as a
global section of the middle sheaf. -/
theorem boundary_eq_zero_iff_lift_section (hS : S.ShortExact) (s : Sections S.X₃) :
    boundaryOfSection hS s = 0 ↔
      ∃ t : Sections S.X₂, S.g.hom.app (op ⊤) t = s := by
  rw [boundary_eq_zero_iff_lift]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨sectionEquiv S.X₂ t, ?_⟩
    rw [← sectionEquiv_naturality, ht, Equiv.apply_symm_apply]
  · rintro ⟨t, ht⟩
    refine ⟨(sectionEquiv S.X₂).symm t, (sectionEquiv S.X₃).injective ?_⟩
    simpa only [sectionEquiv_naturality, Equiv.apply_symm_apply] using ht

/-- A comparison with a Čech–Dolbeault computation of H¹ compatible with
the connecting map. In the application `sectionsToCycles` restricts a
global section to the cover, and `connecting` is the connecting
homomorphism constructed in the complex of cochains. -/
structure Comparison (hS : S.ShortExact) (Z H : Type*) [AddCommGroup H]
    (sectionsToCycles : Sections S.X₃ → Z) (connecting : Z → H) where
  totalToSheaf : H ≃+ Sheaf.H.{e} S.X₁ 1
  commutes (s : Sections S.X₃) :
    totalToSheaf (connecting (sectionsToCycles s)) = boundaryOfSection hS s

/-- A cochain calculation at a single section now determines its canonical
connecting class in sheaf cohomology. -/
theorem boundary_eq_realization {hS : S.ShortExact} {Z H : Type*} [AddCommGroup H]
    {sectionsToCycles : Sections S.X₃ → Z} {connecting : Z → H}
    (cmp : Comparison hS Z H sectionsToCycles connecting) (s : Sections S.X₃) (k : H)
    (computed : connecting (sectionsToCycles s) = k) :
    boundaryOfSection hS s = cmp.totalToSheaf k := by
  rw [← cmp.commutes s, computed]

end NonlinearHodge.PaperGeometry.SheafComparison
