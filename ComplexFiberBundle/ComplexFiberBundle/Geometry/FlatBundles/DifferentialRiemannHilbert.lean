import ComplexFiberBundle.Geometry.Suspension.SuspensionMonodromy
import ComplexFiberBundle.Geometry.FlatBundles.FlatAtlasEquivalence

/-! # The nonlinear Riemann–Hilbert equivalence on differential bundles -/

noncomputable section
open CategoryTheory Set
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.CompleteBundle

open Suspension

universe u
variable {B : ComplexManifold.{u}}

/-- The empty representation is realized by the empty flat bundle. -/
def emptyBundle (Y : ComplexManifold.{u}) [IsEmpty Y.carrier] : CompleteBundle B where
  total := Y
  fiber := Y
  transverse := Y
  projection := ⟨isEmptyElim,fun x => isEmptyElim x⟩
  lift := fun x => isEmptyElim x
  firstIntegral := fun x => isEmptyElim x
  trivialization _ := {
    toOpenPartialHomeomorph := (Homeomorph.empty : Y.carrier ≃ₜ B.carrier × Y.carrier).toOpenPartialHomeomorph
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := by simp
    target_eq := by simp
    proj_toFun := fun x _ => isEmptyElim x }
  covers _ := mem_univ _
  forward _ x _ := isEmptyElim x
  inverse _ q _ := isEmptyElim q.2
  complete := fun _ _ x => isEmptyElim x

variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] [TopologicalSpace Γ] [DiscreteTopology Γ]
  {p : E → B.carrier} (cover : IsCoveringMap p)
  (inv : ∀ a : Γ, ∀ e : E, p (a • e) = p e)
  (D : DeckAtlas p inv) (frame : (s : B.carrier) → CoverFiber p s)
  (free : ∀ s (a : Γ), a • (frame s).val = (frame s).val → a = 1)
  (transitive : ∀ s (c : CoverFiber p s), ∃ a : Γ, a • (frame s).val = c.val)
  [Nonempty B.carrier] [SimplyConnectedSpace E] [LocallyPathConnectedSpace B.carrier]

omit [LocallyPathConnectedSpace B.carrier] in
include cover inv D frame free transitive in
/-- Every representation is realized by the monodromy of a complete
differential bundle. The nonempty case uses its analytic quotient. -/
theorem monodromy_essSurj : (monodromy (B := B)).EssSurj := by
  constructor
  intro T
  let equiv := suspensionRepresentationEquivalence cover inv frame free transitive
  let ρ := equiv.inverse.obj T
  by_cases h : Nonempty ρ.V.carrier
  · letI := h
    letI : MulAction Γ ρ.V.carrier := actionOnPoints ρ
    letI : ContinuousConstSMul Γ ρ.V.carrier := ⟨fun g => (ρ.ρ g).asHom.holomorphic.continuous⟩
    let a := D.completeSuspension (Y := ρ.V) cover.continuous (DeckAtlas.action_analytic ρ)
    exact ⟨a,⟨(D.suspensionTransportIso cover ρ frame free transitive).symm ≪≫ equiv.counitIso.app T⟩⟩
  · letI : IsEmpty ρ.V.carrier := not_nonempty_iff.mp h
    let a : CompleteBundle B := emptyBundle ρ.V
    have cmp : (monodromy (B := B)).obj a ≅ equiv.functor.obj ρ :=
      NatIso.ofComponents (fun _ => Iso.refl ρ.V) (by
        intro b c f
        apply ComplexManifold.HolomorphicMap.ext
        intro x
        exact isEmptyElim (show ρ.V.carrier from x))
    exact ⟨a,⟨cmp ≪≫ equiv.counitIso.app T⟩⟩

/-- Nonlinear Riemann–Hilbert on the category with genuine complete
tangent splittings and differential morphisms. The universal covering and
ordinary local holomorphic first integrals are the geometric inputs. -/
def differentialRepresentationEquivalence : CompleteBundle B ≌ Action ComplexManifold.{u} Γ := by
  let F := monodromy (B := B)
  letI : F.Full := fullyFaithfulMonodromy.full
  letI : F.Faithful := fullyFaithfulMonodromy.faithful
  letI : F.EssSurj := monodromy_essSurj cover inv D frame free transitive
  letI : F.IsEquivalence := {}
  exact F.asEquivalence.trans (suspensionRepresentationEquivalence cover inv frame free transitive).symm


/-- Intrinsic monodromy over a connected complex base. The only topological
existence input is a universal covering space. -/
def differentialMonodromyOfComplexManifold (S : ComplexManifold.{u}) [ConnectedSpace S.carrier]
    (existence : UniversalCoverExistence S.carrier) :
    CompleteBundle S ≌ (FundamentalGroupoid S.carrier ⥤ ComplexManifold.{u}) := by
  let P := (exists_cover_of_complex_manifold S existence).some
  letI : LocallyPathConnectedSpace S.carrier := ChartedSpace.locallyPathConnectedSpace S.model S.carrier
  letI : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let q := P.projection
  letI : TopologicalSpace (deckGroup q) := ⊥
  letI : DiscreteTopology (deckGroup q) := ⟨rfl⟩
  let a (s : S.carrier) : CoverFiber q s :=
    ⟨(surjective_of_pointedCover P.covering s).choose,(surjective_of_pointedCover P.covering s).choose_spec⟩
  let F := monodromy (B := S)
  letI : F.Full := fullyFaithfulMonodromy.full
  letI : F.Faithful := fullyFaithfulMonodromy.faithful
  letI : F.EssSurj := monodromy_essSurj P.covering (deckGroup_preserves q)
    (canonicalDeckAtlas P.covering) a
    (fun s g h => deckGroup_free P.covering _ _ _ (h.trans (one_smul _ _).symm))
    (fun s b => deckGroup_transitive P.covering _ _ ((a s).property.trans b.property.symm))
  letI : F.IsEquivalence := {}
  exact F.asEquivalence

/-- Theorem 3.21, with the fundamental group at the chosen base point. -/
def theorem_3_21 (S : ComplexManifold.{u}) [ConnectedSpace S.carrier]
    (existence : UniversalCoverExistence S.carrier) (s₀ : S.carrier) :
    CompleteBundle S ≌ ComplexManifold.Representations (FundamentalGroup S.carrier s₀) := by
  letI : LocallyPathConnectedSpace S.carrier := ChartedSpace.locallyPathConnectedSpace S.model S.carrier
  letI : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact (differentialMonodromyOfComplexManifold S existence).trans (ComplexManifold.monodromy s₀)

end NonlinearHodge.PaperGeometry.FlatCharts.CompleteBundle
