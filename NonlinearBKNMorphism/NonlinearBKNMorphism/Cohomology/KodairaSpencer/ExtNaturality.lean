import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# Naturality of the Yoneda class of a short exact sequence

The triangulated-category completion axiom extends the first square to a
morphism of triangles. At degree zero, full faithfulness of the embedding
into the derived category lets us identify its third map by cancellation of
the original epimorphism.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated DerivedCategory

namespace NonlinearHodge.PaperGeometry.ExtNaturality

universe w v u

theorem extClass_naturality {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) :
    hS.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1) =
      (Ext.mk₀ φ.τ₃).comp hT.extClass (zero_add 1) := by
  letI := HasDerivedCategory.standard C
  let F := singleFunctor C 0
  have firstSquare : F.map S.f ≫ F.map φ.τ₂ = F.map φ.τ₁ ≫ F.map T.f := by
    rw [← F.map_comp, ← F.map_comp, φ.comm₁₂]
  obtain ⟨k, hk, hδ⟩ := complete_distinguished_triangle_morphism _ _
    hS.singleTriangle_distinguished hT.singleTriangle_distinguished
      (F.map φ.τ₁) (F.map φ.τ₂) firstSquare
  change F.obj S.X₃ ⟶ F.obj T.X₃ at k
  change F.map S.g ≫ k = F.map φ.τ₂ ≫ F.map T.g at hk
  obtain ⟨l, rfl⟩ := F.map_surjective k
  have hl : S.g ≫ l = φ.τ₂ ≫ T.g := F.map_injective (by simpa using hk)
  haveI := hS.epi_g
  have eq : l = φ.τ₃ := (cancel_epi S.g).1 (hl.trans φ.comm₂₃)
  subst l
  ext
  simpa only [Ext.comp_hom, Ext.mk₀_hom, ShortComplex.ShortExact.extClass_hom,
    ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] using! hδ

end NonlinearHodge.PaperGeometry.ExtNaturality
