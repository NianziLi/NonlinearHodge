import NonlinearBKNMorphism.Geometry.Suspension.SuspensionDeckEquivalence
import NonlinearBKNMorphism.Geometry.Suspension.SuspensionAtlas

/-! # The canonical deck action of a simply connected covering -/

noncomputable section
open Set Topology CategoryTheory

namespace NonlinearHodge.PaperGeometry.Suspension

variable {E S : Type*} [TopologicalSpace E] [TopologicalSpace S] (p : E → S)

/-- Deck transformations are the homeomorphic permutations over the base. -/
def deckGroup : Subgroup (Equiv.Perm E) where
  carrier := {g | Continuous g ∧ Continuous g.symm ∧ ∀ x, p (g x) = p x}
  one_mem' := ⟨continuous_id, continuous_id, fun _ => rfl⟩
  mul_mem' {g h} hg hh := ⟨hg.1.comp hh.1, hh.2.1.comp hg.2.1,
    fun x => (hg.2.2 (h x)).trans (hh.2.2 x)⟩
  inv_mem' {g} hg := ⟨hg.2.1, hg.1, fun x => by
    change p (g.symm x) = p x
    simpa using (hg.2.2 (g.symm x)).symm⟩

instance : ContinuousConstSMul (deckGroup p) E :=
  ⟨fun g => g.property.1⟩

omit [TopologicalSpace S] in
theorem deckGroup_preserves (g : deckGroup p) (a : E) : p (g • a) = p a := g.property.2.2 a

variable {p} (cover : IsCoveringMap p)
include cover

/-- The local homeomorphism charts of a covering model the total space on
its base, so local path connectedness lifts automatically. -/
theorem locPathConnected_of_covering [LocallyPathConnectedSpace S] : LocallyPathConnectedSpace E := by
  let chart (x : E) := (cover.isLocalHomeomorph x).choose
  letI : ChartedSpace S E := {
    atlas := range chart
    chartAt := chart
    mem_chart_source := fun x => (cover.isLocalHomeomorph x).choose_spec.1
    chart_mem_atlas := fun x => ⟨x,rfl⟩ }
  exact ChartedSpace.locPathConnectedSpace S E

/-- Uniqueness of lifts makes the deck action free on a connected cover. -/
theorem deckGroup_free [PreconnectedSpace E] (a : E) (g h : deckGroup p)
    (eq : g • a = h • a) : g = h := by
  apply Subtype.ext
  apply Equiv.ext
  exact congrFun (cover.eq_of_comp_eq g.property.1 h.property.1
    (funext fun z => (g.property.2.2 z).trans (h.property.2.2 z).symm) a eq)

/-- Lifting the covering projection to itself in both directions gives
a deck transformation carrying any chosen point to another over the same base. -/
theorem deckGroup_transitive [SimplyConnectedSpace E] [LocallyPathConnectedSpace S]
    (a b : E) (eq : p a = p b) : ∃ g : deckGroup p, g • a = b := by
  letI : LocallyPathConnectedSpace E := locPathConnected_of_covering cover
  let q : C(E,S) := ⟨p,cover.continuous⟩
  obtain ⟨g, ⟨ga,pg⟩, _⟩ := cover.existsUnique_continuousMap_lifts q a b eq.symm
  obtain ⟨h, ⟨hb,ph⟩, _⟩ := cover.existsUnique_continuousMap_lifts q b a eq
  have hg : (h : E → E) ∘ g = id :=
    cover.eq_of_comp_eq (h.continuous.comp g.continuous) continuous_id
      (funext fun z => (congrFun ph (g z)).trans (congrFun pg z)) a (by simp [ga,hb])
  have gh : (g : E → E) ∘ h = id :=
    cover.eq_of_comp_eq (g.continuous.comp h.continuous) continuous_id
      (funext fun z => (congrFun pg (h z)).trans (congrFun ph z)) b (by simp [ga,hb])
  let d : Equiv.Perm E := ⟨g,h,congrFun hg,congrFun gh⟩
  exact ⟨⟨d, g.continuous, h.continuous, congrFun pg⟩, ga⟩

/-- Covering path lifting also gives surjectivity over a path-connected
base once the total space is nonempty. -/
theorem surjective_of_pointedCover [PathConnectedSpace S] [Nonempty E] :
    Function.Surjective p := by
  intro s
  let a := Classical.arbitrary E
  let γ := PathConnectedSpace.somePath (p a) s
  let l := cover.liftPath γ.toContinuousMap a γ.source
  exact ⟨l 1, (congrFun (cover.liftPath_lifts γ.toContinuousMap a γ.source) 1).trans γ.target⟩

section Canonical

universe u
variable {E' S' : Type u} [TopologicalSpace E'] [TopologicalSpace S'] {q : E' → S'}
  (cov : IsCoveringMap q) [SimplyConnectedSpace E'] [LocallyPathConnectedSpace S'] [PathConnectedSpace S']

omit cover in
/-- The fundamental groupoid is equivalent to the one-object category of
the canonical deck group of a simply connected cover. -/
def deckEquivalenceOfSimplyConnected :
    FundamentalGroupoid S' ≌ CategoryTheory.SingleObj (deckGroup q) := by
  let a (s : S') : CoverFiber q s :=
    ⟨(surjective_of_pointedCover cov s).choose,(surjective_of_pointedCover cov s).choose_spec⟩
  let free (s : S') (g : deckGroup q) (hg : g • (a s).val = (a s).val) : g = 1 :=
    deckGroup_free cov _ _ _ (hg.trans (one_smul _ _).symm)
  let transitive (s : S') (b : CoverFiber q s) : ∃ g : deckGroup q, g • (a s).val = b.val :=
    deckGroup_transitive cov _ _ ((a s).property.trans b.property.symm)
  exact (deckFunctor cov (deckGroup_preserves q) a free transitive).asEquivalence

omit cover in
/-- Deck charts are produced from the covering itself after giving its deck
group the discrete topology. -/
def canonicalDeckAtlas :
    letI : TopologicalSpace (deckGroup q) := ⊥
    DeckAtlas q (deckGroup_preserves q) := by
  letI : TopologicalSpace (deckGroup q) := ⊥
  letI : DiscreteTopology (deckGroup q) := ⟨rfl⟩
  exact deckAtlasOfRegularCovering q (deckGroup_preserves q) cov
    (surjective_of_pointedCover cov) (deckGroup_free cov) (deckGroup_transitive cov)

end Canonical

end NonlinearHodge.PaperGeometry.Suspension
