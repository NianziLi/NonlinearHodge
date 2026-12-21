import NonlinearBKNMorphism.Geometry.FlatBundles.FlatBundleReconstruction
import Mathlib.Topology.FiberBundle.Basic

/-! # Horizontal plaque topology from flat product charts -/

noncomputable section
open Set Topology Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts

variable {ι B F : Type*} [TopologicalSpace B] [TopologicalSpace F]

/-- The same fiber points with the discrete topology used for horizontal sheets. -/
structure Plaque (F : Type*) where
  point : F

instance : TopologicalSpace (Plaque F) := ⊥
instance : DiscreteTopology (Plaque F) := ⟨rfl⟩

variable (Z : FiberBundleCore ι B F)

/-- In flat product charts the transition applied to a fixed fiber value
is locally constant in the base on every overlap. -/
def Flat : Prop := ∀ i j (y : F), IsLocallyConstant (fun b : ↥(Z.baseSet i ∩ Z.baseSet j) =>
  Z.coordChange i j b.val y)

variable (flat : Flat Z)

include flat in
private theorem transition_continuous (i j : ι) :
    ContinuousOn (fun x : B × Plaque F => Plaque.mk (Z.coordChange i j x.1 x.2.point))
      ((Z.baseSet i ∩ Z.baseSet j) ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  let W := (Z.baseSet i ∩ Z.baseSet j) ×ˢ (univ : Set (Plaque F))
  let base (v : W) : ↥(Z.baseSet i ∩ Z.baseSet j) := ⟨v.val.1, v.property.1⟩
  have hb : Continuous base := (continuous_subtype_val.fst).subtype_mk _
  let label (v : W) := v.val.2
  have hc : IsLocallyConstant label := (IsLocallyConstant.iff_continuous label).2 continuous_subtype_val.snd
  have hd := ((flat i j x.val.2.point).comp_continuous hb).eventually_eq x
  filter_upwards [hc.eventually_eq x, hd] with w hw hz
  change w.val.2 = x.val.2 at hw
  change Z.coordChange i j w.val.1 x.val.2.point = Z.coordChange i j x.val.1 x.val.2.point at hz
  change Plaque.mk (Z.coordChange i j w.val.1 w.val.2.point) = _
  rw [hw, hz]
  rfl

/-- The flat atlas on the same geometric points with discrete transverse
fiber coordinate. Mathlib's bundle construction supplies its topology. -/
def horizontalCore : FiberBundleCore ι B (Plaque F) where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j b a := ⟨Z.coordChange i j b a.point⟩
  coordChange_self i x hx a := by cases a; simp [Z.coordChange_self i x hx]
  coordChange_comp i j k x hx a := congrArg Plaque.mk (Z.coordChange_comp i j k x hx a.point)
  continuousOn_coordChange := transition_continuous Z flat

/-- The covering needed by reconstruction follows from the flat
trivializing atlas, even if the original fiber is not discrete. -/
theorem horizontal_isCoveringMap : IsCoveringMap (horizontalCore Z flat).proj := by
  intro b
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Plaque F)
  exact IsEvenlyCovered.of_trivialization (t := (horizontalCore Z flat).localTrivAt b)
    (Z.mem_baseSet_at b)

/-- Horizontal sheets retain exactly the points of the original total space. -/
def originalPoints : (horizontalCore Z flat).TotalSpace ≃ Z.TotalSpace where
  toFun x := ⟨x.1, x.2.point⟩
  invFun x := ⟨x.1, ⟨x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem originalPoints_proj (x : (horizontalCore Z flat).TotalSpace) :
    Z.proj (originalPoints Z flat x) = (horizontalCore Z flat).proj x := rfl

end NonlinearHodge.PaperGeometry.FlatCharts
