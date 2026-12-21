import NonlinearBKNMorphism.Geometry.FlatBundles.MonodromyOfDifferentialMorphism

/-! # Monodromy for complete geometric bundles -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts

universe u
variable (B : ComplexManifold.{u})
local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)

/-- Complete flat holomorphic bundles presented by their actual splitting,
ordinary local first integrals, and holomorphic bundle trivializations. -/
structure CompleteBundle where
  total : ComplexManifold.{u}
  fiber : ComplexManifold.{u}
  transverse : ComplexManifold.{u}
  projection : total ⟶ B
  lift : ∀ x, TangentSequence.HorizontalLift (E := total.model) (B := B.model) projection.toFun x
  firstIntegral (x) : FirstIntegral lift transverse x
  trivialization : ∀ _ : B.carrier, Bundle.Trivialization fiber.carrier projection.toFun
  covers (b) : b ∈ (trivialization b).baseSet
  forward (b x) : x ∈ (trivialization b).source → MDifferentiableAt J(total)
    (J(B).prod J(fiber)) (trivialization b) x
  inverse (b q) : q ∈ (trivialization b).target → MDifferentiableAt
    (J(B).prod J(fiber)) J(total) (trivialization b).toOpenPartialHomeomorph.symm q
  complete : PlaqueAtlas.SmoothComplete lift

namespace CompleteBundle

variable {B}

def horizontalProducts (X : CompleteBundle B) :
    HorizontalProducts X.total B X.fiber X.projection.toFun X.lift B.carrier :=
  completeAtlas X.lift X.projection.holomorphic X.firstIntegral X.trivialization
    X.covers X.forward X.inverse X.complete

abbrev Hom (X Y : CompleteBundle B) :=
  HorizontalProducts.DifferentialMorphism (X := X.total) (X' := Y.total) (B := B) (s := X.lift) (s' := Y.lift)

@[ext] theorem Hom.ext {X Y : CompleteBundle B} {m n : X.Hom Y}
    (h : ∀ x, m.val.toFun x = n.val.toFun x) : m = n :=
  Subtype.ext (ComplexManifold.HolomorphicMap.ext h)

instance : Category.{u} (CompleteBundle B) where
  Hom := Hom
  id X := ⟨𝟙 X.total, fun _ => rfl, by
    intro x v
    change mfderiv J(X.total) J(X.total) id x _ = _
    rw [mfderiv_id]
    rfl⟩
  comp {X Y Z} m n := ⟨m.val ≫ n.val, fun x => (n.property.1 _).trans (m.property.1 x), by
    intro x v
    change mfderiv J(X.total) J(Z.total) (n.val.toFun ∘ m.val.toFun) x _ = _
    rw [mfderiv_comp_apply x (n.val.holomorphic _) (m.val.holomorphic _),
      m.property.2]
    exact n.property.2 (m.val.toFun x) v⟩
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

/-- Passage to whole-fiber flat product charts is functorial on the actual
holomorphic maps preserving the tangent splitting. -/
def toAtlasBundle : CompleteBundle B ⥤ AtlasBundle B.carrier where
  obj X := X.horizontalProducts.atlasBundle
  map {X Y} m := HorizontalProducts.atlasMorphismOfDerivative X.horizontalProducts
    Y.horizontalProducts m.val m.property.1 m.property.2
  map_id X := by
    apply AtlasBundle.Hom.ext
    intro z
    change X.horizontalProducts.originalEquiv.symm (X.horizontalProducts.originalEquiv z) = z
    exact Equiv.symm_apply_apply _ _
  map_comp {X Y Z} m n := by
    apply AtlasBundle.Hom.ext
    intro z
    change Z.horizontalProducts.originalEquiv.symm (n.val.toFun (m.val.toFun (X.horizontalProducts.originalEquiv z))) =
      Z.horizontalProducts.originalEquiv.symm (n.val.toFun (Y.horizontalProducts.originalEquiv
        (Y.horizontalProducts.originalEquiv.symm (m.val.toFun (X.horizontalProducts.originalEquiv z)))))
    rw [Equiv.apply_symm_apply]

variable [LocallyPathConnectedSpace B.carrier]

/-- Passage to the product atlas gives a bijection on morphisms. -/
def fullyFaithfulToAtlas : (toAtlasBundle (B := B)).FullyFaithful where
  preimage {X Y} f := (X.horizontalProducts.differentialMorphismEquiv Y.horizontalProducts).symm f
  preimage_map {X Y} f := (X.horizontalProducts.differentialMorphismEquiv Y.horizontalProducts).symm_apply_apply f
  map_preimage {X Y} f := (X.horizontalProducts.differentialMorphismEquiv Y.horizontalProducts).apply_symm_apply f

/-- The nonlinear monodromy functor on complete geometric bundles. -/
def monodromy : CompleteBundle B ⥤ (FundamentalGroupoid B.carrier ⥤ ComplexManifold.{u}) :=
  toAtlasBundle ⋙ AtlasBundle.monodromyFunctor

/-- Full faithfulness uses morphisms of the original complex manifolds and
the differential criterion from the paper. -/
def fullyFaithfulMonodromy : (monodromy (B := B)).FullyFaithful :=
  fullyFaithfulToAtlas.comp AtlasBundle.fullyFaithfulMonodromy

end CompleteBundle

end NonlinearHodge.PaperGeometry.FlatCharts
