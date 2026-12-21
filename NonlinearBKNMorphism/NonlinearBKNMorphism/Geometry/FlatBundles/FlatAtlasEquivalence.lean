import NonlinearBKNMorphism.Geometry.Suspension.SuspensionAtlasLifts
import NonlinearBKNMorphism.Geometry.FlatBundles.FlatAtlasMorphisms
import NonlinearBKNMorphism.Geometry.Coverings.UniversalCoverExistence

/-! # Geometric Riemann–Hilbert equivalence for flat holomorphic product atlases -/

noncomputable section
open CategoryTheory
namespace NonlinearHodge.PaperGeometry.FlatCharts.AtlasBundle

open Suspension
universe u
variable {B E Γ : Type u} [TopologicalSpace B] [TopologicalSpace E] [Group Γ]
    [MulAction Γ E] [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ E]
    {p : E → B} (cover : IsCoveringMap p) (inv : ∀ a : Γ, ∀ e : E, p (a • e) = p e)
    (A : DeckAtlas p inv) (frame : (s : B) → CoverFiber p s)
    (free : ∀ s (a : Γ), a • (frame s).val = (frame s).val → a = 1)
    (transitive : ∀ s (c : CoverFiber p s), ∃ a : Γ, a • (frame s).val = c.val)
    [Nonempty B] [SimplyConnectedSpace E]

include cover inv A frame free transitive in
/-- For every holomorphic transport functor, a geometric product atlas
with that monodromy is given by its deck representation's suspension core. -/
theorem monodromy_essSurj : (monodromyFunctor (B := B)).EssSurj := by
  let e := suspensionRepresentationEquivalence cover inv frame free transitive
  constructor
  intro T
  let M := e.inverse.obj T
  exact ⟨A.suspensionAtlasBundle M,
    ⟨(A.suspensionCoreComparison M cover frame free transitive).symm ≪≫ e.counitIso.app T⟩⟩

/-- Geometric equivalence for flat holomorphic atlases. The source
morphisms are actual maps of total spaces over B, preserving horizontal
path lifting and holomorphic on the fibers. -/
def geometricMonodromyEquivalence : AtlasBundle B ≌ (FundamentalGroupoid B ⥤ ComplexManifold.{u}) := by
  let F := monodromyFunctor (B := B)
  letI : F.Full := fullyFaithfulMonodromy.full
  letI : F.Faithful := fullyFaithfulMonodromy.faithful
  letI : F.EssSurj := monodromy_essSurj cover inv A frame free transitive
  letI : F.IsEquivalence := {}
  exact F.asEquivalence

/-- Based form of the geometric equivalence with biholomorphic deck
representations. -/
def geometricRepresentationEquivalence : AtlasBundle B ≌ Action ComplexManifold.{u} Γ :=
  (geometricMonodromyEquivalence cover inv A frame free transitive).trans
    (suspensionRepresentationEquivalence cover inv frame free transitive).symm

/-- For a connected complex base the only topological existence input
is the ordinary universal-cover existence theorem. -/
def geometricMonodromyOfComplexManifold (S : ComplexManifold.{u}) [ConnectedSpace S.carrier]
    (existence : UniversalCoverExistence S.carrier) :
    AtlasBundle S.carrier ≌ (FundamentalGroupoid S.carrier ⥤ ComplexManifold.{u}) := by
  let P := (exists_cover_of_complex_manifold S existence).some
  letI : LocallyPathConnectedSpace S.carrier := ChartedSpace.locallyPathConnectedSpace S.model S.carrier
  letI : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let q := P.projection
  letI : TopologicalSpace (deckGroup q) := ⊥
  letI : DiscreteTopology (deckGroup q) := ⟨rfl⟩
  let a (s : S.carrier) : CoverFiber q s :=
    ⟨(surjective_of_pointedCover P.covering s).choose,(surjective_of_pointedCover P.covering s).choose_spec⟩
  exact geometricMonodromyEquivalence P.covering (deckGroup_preserves q) (canonicalDeckAtlas P.covering) a
    (fun s g h => deckGroup_free P.covering _ _ _ (h.trans (one_smul _ _).symm))
    (fun s b => deckGroup_transitive P.covering _ _ ((a s).property.trans b.property.symm))

end NonlinearHodge.PaperGeometry.FlatCharts.AtlasBundle
