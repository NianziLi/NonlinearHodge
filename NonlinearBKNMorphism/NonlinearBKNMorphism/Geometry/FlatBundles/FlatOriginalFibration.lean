import NonlinearBKNMorphism.Geometry.FlatBundles.FlatDifferentialAtlas
import NonlinearBKNMorphism.Geometry.Coverings.CoverDeckGroup

/-! # Suspension reconstruction of the original holomorphic fibration -/

noncomputable section
open Set CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts

open Suspension
universe u
variable {X B Y : ComplexManifold.{u}} {f : X.carrier → B.carrier} {ι : Type u}
  {split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}
  (A : HorizontalProducts X B Y f split ι)

/-- Glue the core's representations by the original geometric product charts. -/
def originalEquiv : A.core.TotalSpace ≃ X.carrier where
  toFun v := (A.chart (A.indexAt v.1)).toOpenPartialHomeomorph.symm (v.1, v.2)
  invFun x := ⟨f x, ((A.chart (A.indexAt (f x))) x).2⟩
  left_inv := by
    rintro ⟨s,y⟩
    change Y.carrier at y
    have h := (A.chart (A.indexAt s)).proj_symm_apply' (x := y) (A.covers s)
    dsimp only
    simp_rw [h, (A.chart (A.indexAt s)).apply_symm_apply' (A.covers s)]
    exact congrArg (fun z : B.carrier => (⟨z,y⟩ : A.core.TotalSpace)) h
  right_inv x := (A.chart (A.indexAt (f x))).symm_apply_mk_proj
    ((A.chart _).mem_source.2 (A.covers _))

theorem originalEquiv_proj (v : A.core.TotalSpace) :
    f (A.originalEquiv v) = v.1 :=
  (A.chart _).proj_symm_apply' (A.covers _)

theorem originalEquiv_in_chart (v : A.core.TotalSpace) (i : ι) (hi : v.1 ∈ (A.chart i).baseSet) :
    A.chart i (A.originalEquiv v) = A.core.localTriv i v :=
  ((A.chart (A.indexAt v.1)).mk_coordChange (A.chart i) (A.covers _) hi v.2).symm

variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {p : E → B.carrier} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  (frame : (s : B.carrier) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)
  [Nonempty B.carrier] [SimplyConnectedSpace E]

local notation "R" => atlasRepresentation Y A.core A.flat A.fiberHolomorphic cover invariant frame free transitive
local instance : MulAction Γ (R).V.carrier := actionOnPoints R
local notation "rec" => geometricReconstruction Y A.core A.flat A.fiberHolomorphic cover invariant frame free transitive

/-- The pointwise bijection goes to the original manifold and is built
from its complete horizontal product charts and its monodromy representation. -/
def originalReconstruction : Total Γ E (R).V.carrier ≃ X.carrier :=
  (rec).trans A.originalEquiv

local notation "Φ" => originalReconstruction A cover invariant frame free transitive

theorem originalReconstruction_projects (z : Total Γ E (R).V.carrier) :
    f (Φ z) = project p invariant z :=
  (A.originalEquiv_proj _).trans (geometricReconstruction_projects Y A.core A.flat A.fiberHolomorphic
    cover invariant frame free transitive _)

/-- In flat charts the reconstructed bundle map is a product of the
identity on the base with one biholomorphism independent of the base point. -/
theorem originalReconstruction_localProduct [LocallyPathConnectedSpace B.carrier] (x : B.carrier) :
    ∃ (U : Set B.carrier) (_ : IsOpen U) (_ : x ∈ U) (i : ι), U ⊆ (A.chart i).baseSet ∧
    ∃ (σ : C(U,E)) (_ : ∀ b : U, p (σ b) = b.val) (H : (R).V ≅ Y),
      ∀ (b : U) (y : (R).V.carrier),
        A.chart i (Φ (quotientMap (σ b,y))) = (b.val, H.hom.toFun y) := by
  obtain ⟨U,hU,hx,i,sub,σ,hs,H,hH⟩ := comparison_localProduct_at Y A.core A.flat A.fiberHolomorphic
    cover invariant frame free transitive x
  refine ⟨U,hU,hx,i,sub,σ,hs,H,fun b y => ?_⟩
  change A.chart i (A.originalEquiv (rec (quotientMap (σ b,y)))) = _
  rw [A.originalEquiv_in_chart]
  · exact hH b y
  · have hp := geometricReconstruction_projects Y A.core A.flat A.fiberHolomorphic
      cover invariant frame free transitive (quotientMap (σ b,y))
    change A.core.proj _ ∈ _
    rw [hp.trans (hs b)]
    exact sub b.property

end NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts
