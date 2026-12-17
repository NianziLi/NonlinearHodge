import Mathlib.Algebra.Homology.ShortComplex.Ab
import ComplexFiberBundle.Cohomology.Sheaves.SheafComparison
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# Local lifting in a short exact sequence of abelian sheaves

Sections over each open set detect the kernel. Sections of the quotient
admit lifts after restriction to a neighborhood of any specified point.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace NonlinearHodge.PaperGeometry.SheafLocalLifts

universe u

variable {X : TopCat.{u}}
variable {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}

private abbrev sectionsOn (U : Opens X) :=
  sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)

/-- The first arrow is injective on sections of each open set. -/
theorem injective_app (hS : S.ShortExact) (U : Opens X) :
    Function.Injective (S.f.hom.app (op U)) := by
  haveI : Mono S.f := hS.mono_f
  exact (AddCommGrpCat.mono_iff_injective ((sectionsOn U).map S.f)).mp
    (preserves_mono_of_preservesLimit (sectionsOn U) S.f)

/-- A section of the middle sheaf in the kernel has a unique preimage on the same open. -/
theorem existsUnique_preimage (hS : S.ShortExact) (U : Opens X)
    (b : S.X₂.obj.obj (op U)) (hb : S.g.hom.app (op U) b = 0) :
    ∃! a : S.X₁.obj.obj (op U), S.f.hom.app (op U) a = b := by
  have hex := hS.exact.map_of_mono_of_preservesKernel (sectionsOn U) hS.mono_f inferInstance
  obtain ⟨a, ha⟩ := (S.map (sectionsOn U)).ab_exact_iff.mp hex b hb
  exact ⟨a, ha, fun a' ha' => injective_app hS U (ha'.trans ha.symm)⟩

/-- A section of the quotient lifts in a neighborhood of every point of its domain. -/
theorem exists_local_lift (hS : S.ShortExact) (U : Opens X)
    (c : S.X₃.obj.obj (op U)) (x : U) :
    ∃ (V : Opens X) (i : V ≤ U), x.1 ∈ V ∧
      ∃ b : S.X₂.obj.obj (op V), S.g.hom.app (op V) b = S.X₃.obj.map (homOfLE i).op c := by
  have hlocal := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} S.g).mpr hS.epi_g
  obtain ⟨V, i, hpre, hmem⟩ := hlocal.imageSieve_mem c x.1 x.2
  exact ⟨V, i.le, hmem, hpre⟩

end NonlinearHodge.PaperGeometry.SheafLocalLifts
