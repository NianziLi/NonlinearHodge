import NonlinearBKNMorphism.Geometry.FlatBundles.FlatAtlasCategory

/-! # Local product formula for morphisms on arbitrary flat chart bundles -/

noncomputable section
open CategoryTheory Set
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.FlatCharts.AtlasBundle

universe u
variable {B : Type u} [TopologicalSpace B] (X Y : AtlasBundle B)

def label (i : X.indices) (b : B) (y : X.fiber.carrier) :=
  X.core.coordChange (X.core.indexAt b) i b y

theorem label_endpoint {s t : B} (γ : Path s t) (i : X.indices)
    (patch : ∀ u, γ u ∈ X.core.baseSet i) (y : X.fiber.carrier) :
    X.label i s y = X.label i t (X.endpoint γ y) := by
  have h := continued_chart_constant X.fiber X.core X.flat γ i
    (show (0 : unitInterval) ≤ 1 from bot_le) (fun u _ => patch u) y
  rw [γ.source, γ.target, continuedValue_zero] at h
  exact h

/-- A geometric morphism is jointly a product (b,y) ↦ (b,H(y)) on any
path-connected common chart domain, for a single holomorphic map H. -/
theorem Hom.localProduct (f : X.Hom Y) (i : X.indices) (j : Y.indices) (U : Set B)
    (conn : IsPathConnected U) (hi : U ⊆ X.core.baseSet i) (hj : U ⊆ Y.core.baseSet j) :
    ∃ H : X.fiber ⟶ Y.fiber, ∀ (b : B), b ∈ U → ∀ y : X.fiber.carrier,
      Y.core.localTriv j (f.toFun ⟨b,y⟩) = (b,H.toFun (X.label i b y)) := by
  obtain ⟨x,hx,_⟩ := (show IsPathConnected U from conn)
  let a := transitionIso X.fiber X.core X.hol i (X.core.indexAt x) x
    ⟨hi hx,X.core.mem_baseSet_at _⟩
  let c := transitionIso Y.fiber Y.core Y.hol (Y.core.indexAt x) j x
    ⟨Y.core.mem_baseSet_at _,hj hx⟩
  refine ⟨a.hom ≫ f.fiberMap x ≫ c.hom, ?_⟩
  intro b hb y
  obtain ⟨γ,hγ⟩ := conn.joinedIn b hb x hx
  have l := X.label_endpoint γ i (fun u => hi (hγ u)) y
  have r := Y.label_endpoint γ j (fun u => hj (hγ u)) ((f.fiberMap b).toFun y)
  rw [f.onFiber]
  apply Prod.ext
  · rfl
  change Y.label j b ((f.fiberMap b).toFun y) =
    Y.label j x ((f.fiberMap x).toFun (X.core.coordChange i (X.core.indexAt x) x (X.label i b y)))
  rw [l,r]
  have inv : X.core.coordChange i (X.core.indexAt x) x (X.label i x (X.endpoint γ y)) =
      X.endpoint γ y :=
    (X.core.coordChange_comp _ _ _ x ⟨⟨X.core.mem_baseSet_at _,hi hx⟩,X.core.mem_baseSet_at _⟩ _).trans
      (X.core.coordChange_self _ _ (X.core.mem_baseSet_at _) _)
  rw [inv]
  exact congrArg (Y.label j x) (f.horizontal γ y).symm

/-- Every point admits a common open chart domain on which the total map
is the product of the identity and a single holomorphic map. -/
theorem Hom.localProduct_at [LocallyPathConnectedSpace B] (f : X.Hom Y) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ U ⊆ X.core.baseSet (X.core.indexAt b) ∧
      U ⊆ Y.core.baseSet (Y.core.indexAt b) ∧ ∃ H : X.fiber ⟶ Y.fiber,
        ∀ c ∈ U, ∀ y : X.fiber.carrier,
          Y.core.localTriv (Y.core.indexAt b) (f.toFun ⟨c,y⟩) =
            (c,H.toFun (X.label (X.core.indexAt b) c y)) := by
  let W := X.core.baseSet (X.core.indexAt b) ∩ Y.core.baseSet (Y.core.indexAt b)
  have hw : IsOpen W := (X.core.isOpen_baseSet _).inter (Y.core.isOpen_baseSet _)
  have hb : b ∈ W := ⟨X.core.mem_baseSet_at _,Y.core.mem_baseSet_at _⟩
  let U := pathComponentIn W b
  have sub : U ⊆ W := pathComponentIn_subset
  exact ⟨U, hw.pathComponentIn b, mem_pathComponentIn_self hb,
    fun _ h => (sub h).1, fun _ h => (sub h).2,
    f.localProduct X Y _ _ U (isPathConnected_pathComponentIn hb)
      (fun _ h => (sub h).1) (fun _ h => (sub h).2)⟩

end NonlinearHodge.PaperGeometry.FlatCharts.AtlasBundle
