import ComplexFiberBundle.Geometry.FlatBundles.MonodromyOnTheFiber
import ComplexFiberBundle.Geometry.FlatBundles.PuncturedLineGenerators
import ComplexFiberBundle.Geometry.FlatBundles.PlaneAutomorphisms

/-! # Complete holomorphic suspensions over the three-punctured line

The geometric Riemann–Hilbert construction realizes every action on the
complex plane of dimension two. The chosen frame on the fiber over zero
takes the endpoint of horizontal continuation along each loop to the
value of the original automorphism. -/

noncomputable section

open CategoryTheory
open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.Suspension
open ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

namespace ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

private def baseDomain : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 3}, isOpen_puncturedLine⟩

/-- The open complex submanifold of the line used in the example. -/
def puncturedBase : ComplexManifold.{0} where
  carrier := baseDomain
  model := ℂ

theorem connectedBase : ConnectedSpace puncturedBase.carrier := by
  let : PathConnectedSpace PuncturedLine := Cuts.pathConnected_puncturedLine
  exact inferInstanceAs (ConnectedSpace PuncturedLine)

attribute [local instance] connectedBase

/-- The standard two-dimensional complex manifold. -/
def planeFiber : ComplexManifold.{0} where
  carrier := Plane
  model := Plane

/-- The chosen representation as a holomorphic action with its original
multiplication convention. -/
def planeAction (r : Loops →* PlaneAut) : ComplexManifold.Representations Loops where
  V := planeFiber
  ρ := {
    toFun := fun g => CategoryTheory.End.of (X := planeFiber)
      ⟨(r g).val, mdifferentiable_iff_differentiable.mpr (r g).property.1⟩
    map_one' := by
      apply CategoryTheory.End.ext
      apply ComplexManifold.HolomorphicMap.ext
      intro y
      change (r 1).val y = y
      rw [map_one]
      rfl
    map_mul' := by
      intro g h
      apply CategoryTheory.End.ext
      apply ComplexManifold.HolomorphicMap.ext
      intro y
      change (r (g * h)).val y = (r g).val ((r h).val y)
      rw [map_mul]
      rfl }

/-- On a point, the holomorphic action is precisely the prescribed map. -/
theorem planeAction_apply (r : Loops →* PlaneAut) (g : Loops) (y : Plane) :
    ((planeAction r).ρ g).asHom.toFun y = (r g).val y := rfl

/-- A complete holomorphic flat bundle with the specified typical fiber.
The action is evaluated on the level set over zero. Its identifying
biholomorphism intertwines actual loop transport with the given automorphisms. -/
def HasCompleteSuspension (r : Loops →* PlaneAut) : Prop :=
  ∃ X : CompleteBundle puncturedBase, X.fiber = planeFiber ∧
    ∃ e : (restriction puncturedBase basepoint).obj X ≅ planeAction r,
      ∀ (γ : Path basepoint basepoint) (x : Slice X basepoint),
        e.hom.hom.toFun (loopEndpoint X basepoint γ x) =
          (r (loopClass (S := puncturedBase) basepoint γ)).val (e.hom.hom.toFun x)

/-- The nonempty-fiber construction in the geometric Riemann–Hilbert
equivalence, keeping the actual deck quotient and its prescribed fiber. -/
private theorem realizeOnCover (S : ComplexManifold.{0}) [ConnectedSpace S.carrier]
    (s : S.carrier) (R : ComplexManifold.Representations (FundamentalGroup S.carrier s))
    [Nonempty R.V.carrier] :
    ∃ X : CompleteBundle S, X.fiber = R.V ∧ Nonempty ((restriction S s).obj X ≅ R) := by
  let P := (exists_cover_of_complex_manifold S (PathCover.universal S.carrier)).some
  let : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace S.model S.carrier
  let : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let q := P.projection
  let : TopologicalSpace (deckGroup q) := ⊥
  let : DiscreteTopology (deckGroup q) := ⟨rfl⟩
  let section₀ (b : S.carrier) : CoverFiber q b :=
    ⟨(surjective_of_pointedCover P.covering b).choose,
      (surjective_of_pointedCover P.covering b).choose_spec⟩
  have free : ∀ b (g : deckGroup q), g • (section₀ b).val = (section₀ b).val → g = 1 :=
    fun _ _ h => deckGroup_free P.covering _ _ _ (h.trans (one_smul _ _).symm)
  have transitive : ∀ b (x : CoverFiber q b), ∃ g : deckGroup q, g • (section₀ b).val = x.val :=
    fun b x => deckGroup_transitive P.covering _ _ ((section₀ b).property.trans x.property.symm)
  let E := suspensionRepresentationEquivalence P.covering (deckGroup_preserves q)
    section₀ free transitive
  let F := ComplexManifold.monodromy s
  let T := F.inverse.obj R
  let A := E.inverse.obj T
  let : Nonempty A.V.carrier := inferInstanceAs (Nonempty R.V.carrier)
  let : MulAction (deckGroup q) A.V.carrier := actionOnPoints A
  let : ContinuousConstSMul (deckGroup q) A.V.carrier :=
    ⟨fun g => (A.ρ g).asHom.holomorphic.continuous⟩
  let D := canonicalDeckAtlas P.covering
  let X := D.completeSuspension (B := S) (Y := A.V) P.covering.continuous
    (DeckAtlas.action_analytic A)
  let transport : CompleteBundle.monodromy.obj X ≅ T :=
    (D.suspensionTransportIso P.covering A section₀ free transitive).symm ≪≫ E.counitIso.app T
  let comparison : (inFrames S s).functor.obj X ≅ R :=
    F.functor.mapIso transport ≪≫ F.counitIso.app R
  exact ⟨X, rfl, ⟨(changeAction X s).symm ≪≫ comparison⟩⟩

/-- The suspension for any prescribed monodromy on the three-punctured line. -/
theorem hasCompleteSuspension (r : Loops →* PlaneAut) : HasCompleteSuspension r := by
  let : Nonempty (planeAction r).V.carrier := ⟨(0,0)⟩
  obtain ⟨X,hX,⟨e⟩⟩ := realizeOnCover puncturedBase basepoint (planeAction r)
  refine ⟨X,hX,e,?_⟩
  intro γ x
  let g := loopClass (S := puncturedBase) basepoint γ
  have h := e.hom.comm g
  exact congrArg (fun f : baseFiber X basepoint ⟶ planeFiber => f.toFun x) h

end ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy
end
