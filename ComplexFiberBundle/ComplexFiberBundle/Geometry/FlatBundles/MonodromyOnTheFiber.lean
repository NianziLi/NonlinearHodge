import ComplexFiberBundle.Geometry.FlatBundles.BasedFiberIdentification
import Mathlib.CategoryTheory.Conj

/-! The monodromy functor on the actual base fiber. -/

open Filter Set CategoryTheory
open scoped Manifold ContDiff Topology
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.HolomorphicConnections.Lemma320

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

variable {S : ComplexManifold.{u}} (X Y : CompleteBundle S)

variable [ConnectedSpace S.carrier] (s : S.carrier)

/-- Use the actual fiber instead of the copy in a product chart. -/
def changeFrame : ((inFrames S s).functor.obj X).V ≅ baseFiber X s :=
  (frame X s).symm

def basedAction : ComplexManifold.Representations (FundamentalGroup S.carrier s) where
  V := baseFiber X s
  ρ := (changeFrame X s).conj.toMonoidHom.comp ((inFrames S s).functor.obj X).ρ

def changeAction : (inFrames S s).functor.obj X ≅ basedAction X s := by
  refine Action.mkIso (changeFrame X s) ?_
  intro g
  change _ = (changeFrame X s).hom ≫
    ((changeFrame X s).inv ≫ (((inFrames S s).functor.obj X).ρ g).asHom ≫ (changeFrame X s).hom)
  rw [Iso.hom_inv_id_assoc]
  rfl

variable (S) in
def restriction (s : S.carrier) :
    CompleteBundle S ⥤ ComplexManifold.Representations (FundamentalGroup S.carrier s) :=
  (inFrames S s).functor.copyObj (fun X => basedAction X s) (fun X => changeAction X s)

theorem equivalence (S : ComplexManifold.{u}) [ConnectedSpace S.carrier] (s : S.carrier) :
    (restriction S s).IsEquivalence :=
  Functor.isEquivalence_of_iso ((inFrames S s).functor.isoCopyObj
    (fun X => basedAction X s) (fun X => changeAction X s))

/-- The value of a morphism is literally the restriction of the given map. -/
theorem restriction_apply (m : X ⟶ Y) (x : Slice X s) :
    ((restriction S s).map m).hom.toFun x =
      (⟨m.val.toFun x.val,(m.property.1 x.val).trans x.property⟩ : Slice Y s) := by
  change (identify Y s).symm ((((inFrames S s).functor.map m).hom).toFun
    ((frame X s).hom.toFun x)) = _
  rw [mapInFrame]
  exact (identify Y s).symm_apply_apply _

/-- Transport along a loop by continuation in the horizontal products
of the given connection, read in the original total space. -/
def loopEndpoint (γ : Path s s) (x : Slice X s) : Slice X s :=
  (identify X s).symm
    (X.horizontalProducts.atlasBundle.endpoint γ (identify X s x))

def loopClass (γ : Path s s) : FundamentalGroup S.carrier s :=
  End.of (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk s from ⟦γ⟧)

/-- The group action in the target is parallel transport, with the same
order of multiplication as the fundamental group of mathlib. -/
theorem action_apply (γ : Path s s) (x : Slice X s) :
    ((((restriction S s).obj X).ρ (loopClass s γ)).asHom).toFun x =
      loopEndpoint X s γ x := rfl

end ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

end
