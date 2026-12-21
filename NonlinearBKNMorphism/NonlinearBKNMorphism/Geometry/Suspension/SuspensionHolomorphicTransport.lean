import NonlinearBKNMorphism.Geometry.Suspension.SuspensionTransport
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy

/-! # Holomorphic parallel transport of the flat suspension -/

noncomputable section
open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {S E Γ : Type u} [TopologicalSpace E] [TopologicalSpace S] [Group Γ]
  [MulAction Γ E] [ContinuousConstSMul Γ E] {p : E → S} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  (Y : ComplexManifold.{u}) [MulAction Γ Y.carrier]
  (frame : (s : S) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)

local notation "e" => fun s : S => fiberRepEquiv (Y := Y.carrier) invariant (frame s) (free s) (transitive s)
local notation "F" => transportFunctor (Y := Y.carrier) cover invariant

/-- In any chosen fiber identifications a path acts by one deck transformation. -/
theorem transport_in_frames {s t : S} (γ : Path s t) :
    ∃ g : Γ, ∀ y : Y.carrier,
      (e t).symm (pathTransport cover invariant γ (e s y)) = g⁻¹ • y := by
  obtain ⟨g, hg⟩ := transitive t (coverEndpoint cover γ (frame s))
  refine ⟨g, fun y => ?_⟩
  apply (e t).injective
  rw [(e t).apply_symm_apply]
  change pathTransport cover invariant γ (fiberRep invariant (frame s) y) = _
  rw [pathTransport_onRep]
  have h : coverEndpoint cover γ (frame s) = deckOnFiber invariant g (frame t) :=
    Subtype.ext hg.symm
  rw [h]
  exact fiberRep_translate invariant (frame t) g y

variable (holomorphic : ∀ g : Γ, MDifferentiable 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model)
  (fun y : Y.carrier => g • y))

include holomorphic in
/-- Expressed in the fiber identifications, each transported homotopy
class induces a holomorphic map on the model fiber. -/
theorem transport_holomorphic {s t : FundamentalGroupoid S} (a : s ⟶ t) :
    MDifferentiable 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model)
      (fun y : Y.carrier => (e t.as).symm ((F).map a (e s.as y))) := by
  induction a using Quotient.inductionOn with
  | h γ =>
    obtain ⟨g, hg⟩ := transport_in_frames cover invariant Y frame free transitive γ
    convert holomorphic g⁻¹ using 1
    exact funext hg

/-- The holomorphic suspension transport functor, using one covering lift
per basepoint to present each actual fiber in model-fiber coordinates. -/
def holomorphicTransportFunctor : FundamentalGroupoid S ⥤ ComplexManifold.{u} where
  obj _ := Y
  map {s t} a := {
    toFun := fun y => (e t.as).symm ((F).map a (e s.as y))
    holomorphic := transport_holomorphic cover invariant Y frame free transitive holomorphic a }
  map_id s := by
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    change (e s.as).symm ((F).map (𝟙 s) (e s.as y)) = y
    rw [(F).map_id]
    exact (e s.as).symm_apply_apply y
  map_comp {s t u} a b := by
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    change (e u.as).symm ((F).map (a ≫ b) (e s.as y)) =
      (e u.as).symm ((F).map b (e t.as ((e t.as).symm ((F).map a (e s.as y)))))
    rw [(F).map_comp]
    exact congrArg (fun z => (e u.as).symm ((F).map b z))
      ((e t.as).apply_symm_apply ((F).map a (e s.as y))).symm

/-- Forget the complex structure on each fiber. -/
def carrierFunctor : ComplexManifold.{u} ⥤ Type u where
  obj M := M.carrier
  map f := TypeCat.ofHom f.toFun

/-- The holomorphic functor's underlying fibers are naturally isomorphic
to the actual quotient fibers with path transport. -/
def fiberIdentification :
    (holomorphicTransportFunctor cover invariant Y frame free transitive holomorphic ⋙ carrierFunctor) ≅ F :=
  NatIso.ofComponents (fun s => (e s.as).toIso) (by
    intro s t a
    apply ConcreteCategory.hom_ext
    intro y
    change e t.as ((e t.as).symm ((F).map a (e s.as y))) = (F).map a (e s.as y)
    exact (e t.as).apply_symm_apply _)

end NonlinearHodge.PaperGeometry.Suspension
