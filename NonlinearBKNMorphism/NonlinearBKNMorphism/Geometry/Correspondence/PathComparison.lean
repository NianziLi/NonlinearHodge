import NonlinearBKNMorphism.Geometry.Correspondence.PathCover
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.BasedUniversalCover

/-!
# Comparing the two based path covers

The class of a based path is unchanged when the endpoint is written as a
fundamental groupoid object. The two descriptions give the same continuation
neighborhoods and use inverse precomposition for the deck action.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Step Total openCriterion)
open Set

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u

variable {K : KahlerBase.{u}}

theorem toPaths_point (p : PathCover K) :
    Total.point (K.toPaths p) = endpoint p := rfl

/-- The sheet of continuations in an open set is the first cover's step relation.
The comparison also holds for arbitrary subsets. -/
theorem mem_sheet_iff_step (p q : PathCover K) (U : Set K.S.carrier) :
    q ∈ sheet p U ↔ Step U (K.toPaths p) (K.toPaths q) := by
  constructor
  · rintro ⟨x,δ,hδ,rfl⟩
    exact ⟨δ,fun t => hδ ⟨t,rfl⟩,rfl⟩
  · rintro ⟨δ,hδ,he⟩
    refine ⟨endpoint q,δ,?_,?_⟩
    · rintro _ ⟨t,rfl⟩
      exact hδ t
    · exact congrArg (point (K := K) (x := endpoint q)) he

theorem continuous_toPaths (K : KahlerBase.{u}) :
    Continuous (fun p : PathCover K => K.toPaths p) := by
  apply continuous_def.mpr
  intro W hW p hp
  obtain ⟨U,ho,hp',hU⟩ := openCriterion.mp hW (K.toPaths p) hp
  exact ⟨U,ho,hp',fun q hq => hU _ ((mem_sheet_iff_step p q U).mp hq)⟩

theorem continuous_fromPaths (K : KahlerBase.{u}) :
    Continuous (Y := PathCover K) (fun p : K.Paths => K.toPaths.symm p) := by
  apply continuous_def.mpr
  intro W hW
  apply openCriterion.mpr
  intro p hp
  obtain ⟨U,ho,hp',hU⟩ := hW (K.toPaths.symm p) hp
  exact ⟨U,ho,hp',fun q hq => hU ((mem_sheet_iff_step
    (K.toPaths.symm p) (K.toPaths.symm q) U).mpr hq)⟩

/-- The canonical homeomorphism over the base. -/
def pathsHomeomorph (K : KahlerBase.{u}) : PathCover K ≃ₜ K.Paths where
  toEquiv := K.toPaths
  continuous_toFun := continuous_toPaths K
  continuous_invFun := continuous_fromPaths K

theorem pathsHomeomorph_apply (p : PathCover K) :
    pathsHomeomorph K p = K.toPaths p := rfl

theorem toPaths_smul (γ : K.PiOne) (p : PathCover K) :
    let _ := K.pathAction
    K.toPaths (γ • p) = K.basedAut.symm γ • K.toPaths p := by
  obtain ⟨δ,rfl⟩ := K.basedAut.surjective γ
  rw [K.basedAut.symm_apply_apply]
  exact K.toPaths_deck δ p

theorem pathsHomeomorph_deck (γ : K.Loops) (p : PathCover K) :
    let _ := K.pathAction
    pathsHomeomorph K (K.basedAut γ • p) = γ • pathsHomeomorph K p :=
  K.toPaths_deck γ p

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
