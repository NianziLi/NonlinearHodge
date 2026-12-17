import ComplexFiberBundle.Geometry.FlatBundles.InducedFiberManifold

/-! The based representation in the product chart and the actual base fiber. -/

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

open private paramHol from ComplexFiberBundle.Geometry.FlatBundles.HorizontalHolomorphicMorphisms

/-- The actual level set, with its subspace topology. -/
abbrev Slice (s : S.carrier) := {x : X.total.carrier // X.projection.toFun x = s}

variable (s : S.carrier)

/-- The product chart selected by the existing horizontal atlas at s. -/
def atBase := X.horizontalProducts.chart (X.horizontalProducts.indexAt s)

theorem covers : s ∈ (atBase X s).baseSet :=
  X.horizontalProducts.covers s

theorem onSlice (x : Slice X s) : x.val ∈ (atBase X s).source :=
  (atBase X s).mem_source.mpr (x.property.symm ▸ covers X s)

/-- The chart restricted to the level set is a homeomorphism. -/
def identify : Slice X s ≃ₜ X.fiber.carrier where
  toFun x := (atBase X s x.val).2
  invFun y := ⟨(atBase X s).toOpenPartialHomeomorph.symm (s,y),
    (atBase X s).proj_symm_apply' (covers X s)⟩
  left_inv x := by
    apply Subtype.ext
    change (atBase X s).toOpenPartialHomeomorph.symm (s,(atBase X s x.val).2) = x.val
    have h := (atBase X s).symm_apply_mk_proj (onSlice X s x)
    rw [x.property] at h
    exact h
  right_inv y := congrArg Prod.snd ((atBase X s).apply_symm_apply' (x := y) (covers X s))
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (((atBase X s).toOpenPartialHomeomorph.continuousAt
      (onSlice X s x)).comp continuous_subtype_val.continuousAt).snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((atBase X s).toOpenPartialHomeomorph.symm.continuousAt
      (show (s,y) ∈ (atBase X s).target from (atBase X s).mem_target.mpr (covers X s))).comp
        (continuousAt_const.prodMk continuousAt_id)

local instance sliceCountable : SecondCountableTopology (Slice X s) :=
  (identify X s).isInducing.secondCountableTopology

def baseFiber := Pullback.object X.fiber (identify X s)

def frame : baseFiber X s ≅ X.fiber := Pullback.iso X.fiber (identify X s)

theorem fiberInclusion :
    MDifferentiable 𝓘(ℂ,(baseFiber X s).model) 𝓘(ℂ,X.total.model)
      (fun z : (baseFiber X s).carrier => (show Slice X s from z).val) := by
  have e : (fun z : (baseFiber X s).carrier => (show Slice X s from z).val) =
      fiberParam (atBase X s) s ∘ (frame X s).hom.toFun := by
    funext z
    exact congrArg Subtype.val ((identify X s).symm_apply_apply z).symm
  rw [e]
  intro z
  exact (paramHol (covers X s) (X.horizontalProducts.inverse _) _).comp z
    ((frame X s).hom.holomorphic z)

theorem frameVal (x : Slice X s) :
    (frame X s).hom.toFun x = (X.horizontalProducts.originalEquiv.symm x.val).2 := by
  let A := X.horizontalProducts
  change (A.chart (A.indexAt s) x.val).2 =
    (A.chart (A.indexAt (X.projection.toFun x.val)) x.val).2
  rw [x.property]

theorem frameInvVal (y : X.fiber.carrier) :
    (show Slice X s from (frame X s).inv.toFun y).val =
      X.horizontalProducts.originalEquiv ⟨s,y⟩ := rfl

variable [ConnectedSpace S.carrier]

/-- The categorical equivalence expressed in horizontal product coordinates.
The existence argument for the universal covering is now internal. -/
def inFrames (S : ComplexManifold.{u}) [ConnectedSpace S.carrier] (s : S.carrier) :
    CompleteBundle S ≌ ComplexManifold.Representations (FundamentalGroup S.carrier s) :=
  CompleteBundle.theorem_3_21 S (PathCover.universal S.carrier) s

theorem mapInFrame (m : X ⟶ Y) (x : Slice X s) :
    (((inFrames S s).functor.map m).hom).toFun ((frame X s).hom.toFun x) =
      (frame Y s).hom.toFun ⟨m.val.toFun x.val,(m.property.1 x.val).trans x.property⟩ := by
  rw [frameVal,frameVal]
  let A := X.horizontalProducts
  let D := Y.horizontalProducts
  change (D.originalEquiv.symm (m.val.toFun (A.originalEquiv
    ⟨s,(A.originalEquiv.symm x.val).2⟩))).2 =
      (D.originalEquiv.symm (m.val.toFun x.val)).2
  have eq : (⟨s,(A.originalEquiv.symm x.val).2⟩ : A.core.TotalSpace) =
      A.originalEquiv.symm x.val :=
    congrArg (fun b => (⟨b,(A.originalEquiv.symm x.val).2⟩ : A.core.TotalSpace)) x.property.symm
  rw [eq,Equiv.apply_symm_apply]

end ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

end
