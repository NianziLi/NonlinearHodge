import NonlinearBKNMorphism.Geometry.Coverings.UniversalDeck
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! # The topological universal-cover input for the holomorphic suspension -/

noncomputable section
open Set Topology CategoryTheory

namespace NonlinearHodge.PaperGeometry.Suspension

universe u

/-- Data required of a simply connected covering. Its deck action and
surjectivity are derived in `UniversalDeck`. -/
structure SimplyConnectedCover (S : Type u) [TopologicalSpace S] where
  total : Type u
  [topology : TopologicalSpace total]
  [simplyConnected : SimplyConnectedSpace total]
  projection : total → S
  covering : IsCoveringMap projection

attribute [instance] SimplyConnectedCover.topology SimplyConnectedCover.simplyConnected

/-- Every neighborhood of a point on a normed-space manifold contains a
chart ball through that point. The ball and its inverse chart image are contractible. -/
theorem exists_contractible_chart_neighborhood {M V : Type*} [TopologicalSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V M]
    (x : M) {O : Set M} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ U : Set M, x ∈ U ∧ IsOpen U ∧ U ⊆ O ∧ ContractibleSpace U := by
  let e := chartAt V x
  have hxS : x ∈ e.source := mem_chart_source V x
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' O) := e.symm.isOpen_inter_preimage hO
  have hxW : e x ∈ e.target ∩ e.symm ⁻¹' O := ⟨e.map_source hxS, by simpa [e.left_inv hxS] using hx⟩
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hW (e x) hxW
  let B := Metric.ball (e x) r
  let U := e.source ∩ e ⁻¹' B
  have imageU : e '' U = B := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv.2
    · intro hy
      have ht := (hB hy).1
      exact ⟨e.symm y, ⟨e.map_target ht, by change e (e.symm y) ∈ B; rwa [e.right_inv ht]⟩, e.right_inv ht⟩
  have hUO : U ⊆ O := by
    intro v hv
    have h := (hB hv.2).2
    change e.symm (e v) ∈ O at h
    rwa [e.left_inv hv.1] at h
  have : ContractibleSpace B :=
    (convex_ball (e x) r).contractibleSpace ⟨e x, Metric.mem_ball_self hr⟩
  exact ⟨U, ⟨hxS, Metric.mem_ball_self hr⟩, e.isOpen_inter_preimage Metric.isOpen_ball, hUO,
    (e.homeomorphOfImageSubsetSource (s := U) inter_subset_left imageU).contractibleSpace⟩

/-- The only external existence implication in this reduction is the
classical universal covering theorem for path-connected, locally
path-connected spaces with a simply connected neighborhood at every point. -/
def UniversalCoverExistence (S : Type u) [TopologicalSpace S] : Prop :=
  PathConnectedSpace S → LocallyPathConnectedSpace S →
    (∀ x : S, ∃ U : Set S, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U) →
    Nonempty (SimplyConnectedCover S)

/-- The hypotheses of the external covering-space theorem follow from
connectedness and the local ball charts of a complex manifold. -/
theorem exists_cover_of_complex_manifold (S : ComplexManifold.{u}) [ConnectedSpace S.carrier]
    (existence : UniversalCoverExistence S.carrier) : Nonempty (SimplyConnectedCover S.carrier) := by
  have : LocallyPathConnectedSpace S.carrier := ChartedSpace.locallyPathConnectedSpace S.model S.carrier
  apply existence (pathConnectedSpace_iff_connectedSpace.mpr inferInstance) inferInstance
  intro x
  obtain ⟨U,hx,hU,_,h⟩ := exists_contractible_chart_neighborhood (V := S.model) x isOpen_univ (mem_univ x)
  have : ContractibleSpace U := h
  exact ⟨U,hx,hU,inferInstance⟩

/-- Restricting the deck equivalence to the automorphisms of a basepoint
identifies the fundamental group with the group acting on the suspension. -/
def SimplyConnectedCover.fundamentalGroupEquivDeck {S : Type u} [TopologicalSpace S]
    [LocallyPathConnectedSpace S] [PathConnectedSpace S] (P : SimplyConnectedCover S) (s : S) :
    FundamentalGroup S s ≃* deckGroup P.projection := by
  let e := deckEquivalenceOfSimplyConnected P.covering
  let t := e.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk s)
  exact t.trans (SingleObj.toEnd (deckGroup P.projection)).symm

/-- The universal covering existence input gives the same cover both for
the path groupoid equivalence and for the deck action by the fundamental group. -/
theorem exists_deck_equivalence_of_complex_manifold (S : ComplexManifold.{u})
    [ConnectedSpace S.carrier] (existence : UniversalCoverExistence S.carrier) :
    ∃ P : SimplyConnectedCover S.carrier,
      Nonempty (FundamentalGroupoid S.carrier ≌ SingleObj (deckGroup P.projection)) ∧
      ∀ s : S.carrier, Nonempty (FundamentalGroup S.carrier s ≃* deckGroup P.projection) := by
  have : LocallyPathConnectedSpace S.carrier := ChartedSpace.locallyPathConnectedSpace S.model S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨P⟩ := exists_cover_of_complex_manifold S existence
  exact ⟨P, ⟨deckEquivalenceOfSimplyConnected P.covering⟩,
    fun s => ⟨P.fundamentalGroupEquivDeck s⟩⟩

end NonlinearHodge.PaperGeometry.Suspension
