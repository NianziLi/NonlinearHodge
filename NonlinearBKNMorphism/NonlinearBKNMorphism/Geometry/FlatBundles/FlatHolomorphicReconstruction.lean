import NonlinearBKNMorphism.Geometry.FlatBundles.FlatHolomorphicContinuation

/-! # Fiberwise biholomorphic reconstruction of a flat product atlas -/

noncomputable section
open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts

open Suspension
universe u
variable {ι B : Type u} [TopologicalSpace B] (Y : ComplexManifold.{u})
  (Z : FiberBundleCore ι B Y.carrier) (flat : Flat Z) (hol : FiberHolomorphic Y Z)

local notation "P" => horizontalCore Z flat
local notation "cov" => horizontal_isCoveringMap Z flat

def pointFrame (s : B) : Y.carrier ≃ CoverFiber (P).proj s where
  toFun y := ⟨⟨s, ⟨y⟩⟩, rfl⟩
  invFun y := y.val.2.point
  left_inv _ := rfl
  right_inv y := by obtain ⟨⟨b,⟨y⟩⟩,rfl⟩ := y; rfl

local notation "e" => pointFrame Y Z flat
local notation "H" => horizontalFunctor cov

/-- Global monodromy of the original flat holomorphic atlas. -/
def atlasTransport : FundamentalGroupoid B ⥤ ComplexManifold.{u} where
  obj _ := Y
  map {s t} a := {
    toFun := fun y => (e t.as).symm ((H).map a (e s.as y))
    holomorphic := by
      induction a using Quotient.inductionOn with
      | h γ => exact continuedValue_holomorphic Y Z flat hol γ }
  map_id s := by
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    change (e s.as).symm ((H).map (𝟙 s) (e s.as y)) = y
    rw [(H).map_id]
    rfl
  map_comp {s t u} a b := by
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    change (e u.as).symm ((H).map (a ≫ b) (e s.as y)) =
      (e u.as).symm ((H).map b (e t.as ((e t.as).symm ((H).map a (e s.as y)))))
    rw [(H).map_comp]
    exact congrArg (fun z => (e u.as).symm ((H).map b z))
      ((e t.as).apply_symm_apply ((H).map a (e s.as y))).symm

def atlasFiberIdentification : atlasTransport Y Z flat hol ⋙ carrierFunctor ≅ H :=
  NatIso.ofComponents (fun s => (e s.as).toIso) (by
    intro s t a
    apply ConcreteCategory.hom_ext
    intro y
    exact (e t.as).apply_symm_apply _)

variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {p : E → B} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  (frame : (s : B) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)
  [Nonempty B] [SimplyConnectedSpace E]

local notation "RH" => suspensionRepresentationEquivalence cover invariant frame free transitive
local notation "T" => atlasTransport Y Z flat hol

/-- The representation on a complex fiber obtained from the given atlas. -/
def atlasRepresentation : Action ComplexManifold.{u} Γ := (RH).inverse.obj T

local notation "R" => atlasRepresentation Y Z flat hol cover invariant frame free transitive
local instance : MulAction Γ (R).V.carrier := actionOnPoints R

/-- The original and reconstructed transports are naturally biholomorphic
fiberwise, with both arrows genuine holomorphic maps. -/
def biholomorphicReconstruction :
    representedTransport cover invariant frame free transitive R ≅ T :=
  (RH).counitIso.app T

local notation "Ψ" => biholomorphicReconstruction Y Z flat hol cover invariant frame free transitive

/-- Naturality on the actual quotient fibers and the actual horizontal
sheets of the original bundle. -/
def geometricFiberIso :
    transportFunctor (Y := (R).V.carrier) cover invariant ≅ H :=
  (fiberIdentification cover invariant (R).V frame free transitive (fun g => ((R).ρ g).asHom.holomorphic)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight Ψ carrierFunctor ≪≫ atlasFiberIdentification Y Z flat hol

local notation "Φ" => geometricFiberIso Y Z flat hol cover invariant frame free transitive

/-- Actual total-space equivalence from the holonomy suspension to the
original bundle, over the identity of the base. -/
def geometricReconstruction : Total Γ E (R).V.carrier ≃ Z.TotalSpace :=
  (sigmaFiberEquiv (project (Y := (R).V.carrier) p invariant)).symm.trans
    ((Equiv.sigmaCongrRight (fun s => ((Φ).app (.mk s)).toEquiv)).trans
      ((sigmaFiberEquiv (P).proj).trans (originalPoints Z flat)))

local notation "rec" => geometricReconstruction Y Z flat hol cover invariant frame free transitive

theorem geometricReconstruction_projects (z : Total Γ E (R).V.carrier) :
    Z.proj (rec z) = project p invariant z :=
  (((Φ).app (.mk (project p invariant z))).hom ⟨z,rfl⟩).property

theorem geometricReconstruction_onFiber {s : B} (z : Fiber (Y := (R).V.carrier) invariant s) :
    rec z.val = originalPoints Z flat ((((Φ).app (.mk s)).hom z).val) := by
  obtain ⟨z,rfl⟩ := z
  rfl

theorem geometricReconstruction_transport {s t : B} (γ : Path s t)
    (z : Fiber (Y := (R).V.carrier) invariant s) :
    rec (pathTransport cover invariant γ z).val = originalPoints Z flat
      (coverEndpoint cov γ (((Φ).app (.mk s)).hom z)).val := by
  rw [geometricReconstruction_onFiber]
  have h := (Φ).hom.naturality
    (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk t from ⟦γ⟧)
  exact congrArg (fun a : CoverFiber (P).proj t => originalPoints Z flat a.val) (types_congr_hom h z)

/-- In the chosen fiber coordinates the comparison on the geometric total
space applies exactly the holomorphic component of the counit. -/
theorem geometricReconstruction_onRep (s : B) (y : (R).V.carrier) :
    rec (quotientMap ((frame s).val,y)) =
      (⟨s, ((Ψ).app (.mk s)).hom.toFun y⟩ : Z.TotalSpace) := by
  change rec (fiberRep invariant (frame s) y).val = _
  rw [geometricReconstruction_onFiber]
  let a := fiberRepEquiv (Y := (R).V.carrier) invariant (frame s) (free s) (transitive s)
  change (⟨s, ((Ψ).app (.mk s)).hom.toFun (a.symm (a y))⟩ : Z.TotalSpace) = _
  rw [a.symm_apply_apply]

end NonlinearHodge.PaperGeometry.FlatCharts
