import ComplexFiberBundle.Geometry.FlatBundles.UniversalCoverFromPaths
import ComplexFiberBundle.Topology.Coverings.CoverDeckGroup
import ComplexFiberBundle.Topology.Surfaces.WordSurfacePeriodRank

/-! A pointed universal cover for the polygon presentation, with the
left deck action determined by the endpoints of lifted paths. -/
noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent (deckGroup deckEval)
namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

set_option maxHeartbeats 2400000

variable {S E : Type} [TopologicalSpace S] [TopologicalSpace E]

/-- The permutation and homeomorphism models for the deck group have
the same left action on the covering space. -/
def deckHomeomorphismEquiv (p : E → S) : Suspension.deckGroup p ≃* deckGroup p where
  toFun g := ⟨⟨g.val,g.property.1,g.property.2.1⟩,g.property.2.2⟩
  invFun g := ⟨g.val.toEquiv,g.val.continuous,g.val.symm.continuous,g.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv g := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    rfl
  map_mul' g h := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    rfl

/-- Choose the fibre representatives through the prescribed point. In the
categorical fundamental group the deck functor records inverse displacement.
The order correction on polygon loops reverses that inversion. -/
theorem pointedDeckEndpoint [LocallyPathConnectedSpace S] [SimplyConnectedSpace E]
    {p : E → S} (hp : IsCoveringMap p) (surj : Function.Surjective p)
    {s : S} (x₀ : E) (hx₀ : p x₀ = s) :
    ∃ D : FundamentalGroup S s ≃* deckGroup p, ∀ α : Path s s,
      deckEval D ((orderCorrection s).symm (PolygonEdgePresentation.loop α)) x₀ =
        (Suspension.coverEndpoint hp α ⟨x₀,hx₀⟩).val := by
  classical
  have sel (r : S) : ∃ y : E, p y = r ∧ (r = s → y = x₀) := by
    by_cases h : r = s
    · subst r
      exact ⟨x₀,hx₀,fun _ => rfl⟩
    obtain ⟨y,hy⟩ := surj r
    exact ⟨y,hy,fun hr => (h hr).elim⟩
  choose y hy hy₀ using sel
  let b : (r : S) → Suspension.CoverFiber p r := fun r => ⟨y r,hy r⟩
  have hb : b s = ⟨x₀,hx₀⟩ := Subtype.ext (hy₀ s rfl)
  have free (r : S) (g : Suspension.deckGroup p)
      (hg : g • (b r).val = (b r).val) : g = 1 :=
    Suspension.deckGroup_free hp _ _ _ (hg.trans (one_smul _ _).symm)
  have transitive (r : S) (z : Suspension.CoverFiber p r) :
      ∃ g : Suspension.deckGroup p, g • (b r).val = z.val :=
    Suspension.deckGroup_transitive hp _ _ ((b r).property.trans z.property.symm)
  let D := Suspension.deckGroupEquiv hp (Suspension.deckGroup_preserves p) b free transitive s
  refine ⟨D.trans (deckHomeomorphismEquiv p),fun α => ?_⟩
  let a : FundamentalGroup S s := FundamentalGroup.fromArrow (PolygonEdgePresentation.loop α)
  have hl : orderCorrection s a = (PolygonEdgePresentation.loop α)⁻¹ := rfl
  have ha : (orderCorrection s).symm (PolygonEdgePresentation.loop α) = a⁻¹ := by
    apply (orderCorrection s).injective
    rw [MulEquiv.apply_symm_apply,map_inv,hl,inv_inv]
  have hd : D a = (Suspension.displacement hp b transitive α)⁻¹ := rfl
  change D ((orderCorrection s).symm (PolygonEdgePresentation.loop α)) • x₀ = _
  rw [ha,map_inv,hd,inv_inv]
  have he := Suspension.displacement_spec hp b transitive α
  rw [hb] at he
  exact he

/-- The based lifts of all polygon loops end at the prescribed left deck
translates, for any chosen simply connected cover. -/
theorem pointedDeckEquiv [LocallyPathConnectedSpace S] [SimplyConnectedSpace E]
    {p : E → S} (hp : IsCoveringMap p) (surj : Function.Surjective p)
    {s : S} (x₀ : E) (hx₀ : p x₀ = s) :
    ∃ D : FundamentalGroup S s ≃* deckGroup p, ∀ α : Path s s,
      ∃ β : Path x₀ (deckEval D ((orderCorrection s).symm (PolygonEdgePresentation.loop α)) x₀),
        ∀ t, p (β t) = α t := by
  obtain ⟨D,hD⟩ := pointedDeckEndpoint hp surj x₀ hx₀
  refine ⟨D,fun α => ?_⟩
  rw [hD α]
  exact ⟨Suspension.coverLift hp α ⟨x₀,hx₀⟩,
    Suspension.projects_coverLift hp α ⟨x₀,hx₀⟩⟩

/-- Local contractibility of charts and the path-class construction give
a universal cover of a connected surface together with a based deck
identification that uses the traversal order of the oriented edge loops. -/
theorem pointedUniversalDeck (S : Type) [TopologicalSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] (s : S) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : SimplyConnectedSpace E)
      (p : E → S) (_ : IsCoveringMap p) (_ : Function.Surjective p)
      (x₀ : E) (_ : p x₀ = s) (D : FundamentalGroup S s ≃* deckGroup p),
      ∀ α : Path s s,
        ∃ β : Path x₀ (deckEval D ((orderCorrection s).symm (PolygonEdgePresentation.loop α)) x₀),
          ∀ t, p (β t) = α t := by
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  let : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hsc (x : S) : ∃ U : Set S, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U := by
    obtain ⟨U,hx,hU,_,h⟩ := Suspension.exists_contractible_chart_neighborhood (V := ℂ)
      x isOpen_univ (Set.mem_univ x)
    let : ContractibleSpace U := h
    exact ⟨U,hx,hU,inferInstance⟩
  obtain ⟨P⟩ := ComplexFiberBundle.Geometry.FlatBundles.PathCover.universal S
    inferInstance inferInstance hsc
  have hs := Suspension.surjective_of_pointedCover P.covering
  obtain ⟨x₀,hx₀⟩ := hs s
  exact ⟨P.total,P.topology,P.simplyConnected,P.projection,P.covering,hs,x₀,hx₀,
    pointedDeckEquiv P.covering hs x₀ hx₀⟩

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
end
