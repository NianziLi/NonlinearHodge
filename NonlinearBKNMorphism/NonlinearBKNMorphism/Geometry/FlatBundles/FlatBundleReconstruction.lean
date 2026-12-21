import NonlinearBKNMorphism.Geometry.Suspension.SuspensionRepresentation

/-! # Reconstruction from complete continuation in the horizontal topology

The covering q is on the points of the original bundle with the topology
in which horizontal plaques are open sheets. It is a separate geometric
input to construct this covering topology from a differential connection.
-/

noncomputable section
open CategoryTheory

namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {S X E Γ : Type u} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
  {q : X → S} (horizontal : IsCoveringMap q)
  {p : E → S} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  (frame : (s : S) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)

/-- Parallel transport in the original bundle with its covering topology
of horizontal plaques, by unique continuation of prescribed initial points. -/
def horizontalFunctor : FundamentalGroupoid S ⥤ Type u where
  obj s := CoverFiber q s.as
  map {s t} γ := TypeCat.ofHom <| Quotient.lift (fun η : Path s.as t.as => coverEndpoint horizontal η)
    (fun _ _ h => funext (coverEndpoint_homotopic horizontal h)) γ
  map_id s := ConcreteCategory.hom_ext _ _ (coverEndpoint_refl horizontal)
  map_comp γ δ := by
    induction γ using Quotient.inductionOn with
    | h η =>
      induction δ using Quotient.inductionOn with
      | h θ => exact ConcreteCategory.hom_ext _ _ (coverEndpoint_trans horizontal η θ)

local notation "D" => deckFunctor cover invariant frame free transitive

variable [Nonempty S] [SimplyConnectedSpace E]

/-- Applied to the actual horizontal transport groupoid functor, the
inverse equivalence extracts its deck representation. -/
def deckRepresentationEquivalence : Action (Type u) Γ ≌ (FundamentalGroupoid S ⥤ Type u) :=
  (Action.functorCategoryEquivalence (Type u) Γ).trans
    (Equivalence.congrLeft (E := Type u) (D).asEquivalence.symm)

local notation "A" => deckRepresentationEquivalence cover invariant frame free transitive

def continuationAction : Action (Type u) Γ := (A).inverse.obj (horizontalFunctor horizontal)

@[instance_reducible] def mulActionOnSet (M : Action (Type u) Γ) : MulAction Γ M.V where
  smul g y := (M.ρ g).asHom y
  one_smul y := congrArg (fun f : End M.V => f.asHom y) M.ρ.map_one
  mul_smul g h y := congrArg (fun f : End M.V => f.asHom y) (M.ρ.map_mul g h)

section Representation
variable (M : Action (Type u) Γ)
local instance instMulActionV_paperGeometry : MulAction Γ M.V := mulActionOnSet M

/-- Actual quotient-fiber transport realizes any set representation after
the selected lift identifies each fiber with its model. -/
def setFiberIdentification :
    (A).functor.obj M ≅ transportFunctor (Y := M.V) cover invariant :=
  NatIso.ofComponents (fun s =>
    (fiberRepEquiv (Y := M.V) invariant (frame s.as) (free s.as) (transitive s.as)).toIso) (by
    intro s t a
    induction a using Quotient.inductionOn with
    | h γ =>
      apply ConcreteCategory.hom_ext
      intro y
      change M.V at y
      change fiberRep invariant (frame t.as) ((M.ρ ((displacement cover frame transitive γ)⁻¹)).asHom y) =
        pathTransport cover invariant γ (fiberRep invariant (frame s.as) y)
      rw [pathTransport_onRep]
      let g := displacement cover frame transitive γ
      have ht : coverEndpoint cover γ (frame s.as) = deckOnFiber invariant g (frame t.as) :=
        Subtype.ext (displacement_spec cover frame transitive γ).symm
      rw [ht]
      exact (fiberRep_translate invariant (frame t.as) g y).symm)

end Representation

local notation "M" => continuationAction horizontal cover invariant frame free transitive
local instance : MulAction Γ (M).V := mulActionOnSet M

/-- Comparison of the actual fibers of the holonomy suspension with the
original geometric fibers. Naturality gives compatibility with continuation. -/
def reconstructionFiberIso :
    transportFunctor (Y := (M).V) cover invariant ≅ horizontalFunctor horizontal :=
  (setFiberIdentification cover invariant frame free transitive M).symm ≪≫
    (A).counitIso.app (horizontalFunctor horizontal)

/-- Canonical decomposition of a total space into its fibers. -/
def sigmaFiberEquiv {B T : Type*} (π : T → B) : (Σ s, {z : T // π z = s}) ≃ T where
  toFun u := u.2.val
  invFun z := ⟨π z, z, rfl⟩
  left_inv := by rintro ⟨_,⟨z,rfl⟩⟩; rfl
  right_inv _ := rfl

local notation "Φ" => reconstructionFiberIso horizontal cover invariant frame free transitive

/-- An equivalence of the underlying total spaces, obtained by assembling
the fiber comparison. It commutes with projection and horizontal transport. -/
def reconstructionEquiv : Total Γ E (M).V ≃ X :=
  (sigmaFiberEquiv (project (Y := (M).V) p invariant)).symm.trans
    ((Equiv.sigmaCongrRight (fun s => ((Φ).app (.mk s)).toEquiv)).trans (sigmaFiberEquiv q))

theorem reconstructionEquiv_projects (z : Total Γ E (M).V) :
    q (reconstructionEquiv horizontal cover invariant frame free transitive z) =
      project p invariant z :=
  (((Φ).app (.mk (project p invariant z))).hom ⟨z,rfl⟩).property

theorem reconstructionEquiv_onFiber {s : S} (z : Fiber (Y := (M).V) invariant s) :
    reconstructionEquiv horizontal cover invariant frame free transitive z.val =
      (((Φ).app (.mk s)).hom z).val := by
  obtain ⟨z,rfl⟩ := z
  rfl

theorem reconstructionEquiv_transport {s t : S} (γ : Path s t) (z : Fiber (Y := (M).V) invariant s) :
    reconstructionEquiv horizontal cover invariant frame free transitive
      (pathTransport cover invariant γ z).val =
        (coverEndpoint horizontal γ (((Φ).app (.mk s)).hom z)).val := by
  rw [reconstructionEquiv_onFiber]
  have h := (Φ).hom.naturality
    (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk t from ⟦γ⟧)
  have hz := types_congr_hom h z
  exact congrArg (fun v : CoverFiber q t => v.val) hz

end NonlinearHodge.PaperGeometry.Suspension
