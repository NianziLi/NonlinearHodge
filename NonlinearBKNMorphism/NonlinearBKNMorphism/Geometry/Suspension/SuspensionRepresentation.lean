import NonlinearBKNMorphism.Geometry.Suspension.SuspensionDeckEquivalence

/-! # Holomorphic deck representations and geometric suspension transport -/

noncomputable section
open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {S E Γ : Type u} [TopologicalSpace E] [TopologicalSpace S] [Group Γ]
  [MulAction Γ E] [ContinuousConstSMul Γ E] {p : E → S} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  (frame : (s : S) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)

local notation "D" => deckFunctor cover invariant frame free transitive

/-- The actual action on points underlying a representation by biholomorphisms. -/
@[instance_reducible] def actionOnPoints (M : Action ComplexManifold.{u} Γ) : MulAction Γ M.V.carrier where
  smul g y := (M.ρ g).asHom.toFun y
  one_smul y := congrArg (fun f : End M.V => f.asHom.toFun y) M.ρ.map_one
  mul_smul g h y := congrArg (fun f : End M.V => f.asHom.toFun y) (M.ρ.map_mul g h)

variable (M : Action ComplexManifold.{u} Γ)

local instance : MulAction Γ M.V.carrier := actionOnPoints M

/-- The flat quotient construction, followed by holomorphic path transport,
for a bundled holomorphic deck-group representation. -/
def representedTransport : FundamentalGroupoid S ⥤ ComplexManifold.{u} :=
  holomorphicTransportFunctor cover invariant M.V frame free transitive
    (fun g => (M.ρ g).asHom.holomorphic)

/-- On every path class the quotient construction acts in the chosen fiber
coordinates by the original representation applied to the deck morphism. -/
theorem representedTransport_map {s t : FundamentalGroupoid S} (a : s ⟶ t) :
    (representedTransport cover invariant frame free transitive M).map a = (M.ρ ((D).map a)).asHom := by
  induction a using Quotient.inductionOn with
  | h γ =>
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    change M.V.carrier at y
    let e (b : S) := fiberRepEquiv (Y := M.V.carrier) invariant (frame b) (free b) (transitive b)
    change (e t.as).symm (pathTransport cover invariant γ (fiberRep invariant (frame s.as) y)) =
      (displacement cover frame transitive γ)⁻¹ • y
    apply (e t.as).injective
    rw [(e t.as).apply_symm_apply, pathTransport_onRep]
    let g := displacement cover frame transitive γ
    have ht : coverEndpoint cover γ (frame s.as) = deckOnFiber invariant g (frame t.as) :=
      Subtype.ext (displacement_spec cover frame transitive γ).symm
    rw [ht]
    exact fiberRep_translate invariant (frame t.as) g y

/-- Transport in the quotient is functorial in equivariant holomorphic maps. -/
def suspensionTransport : Action ComplexManifold.{u} Γ ⥤
    FundamentalGroupoid S ⥤ ComplexManifold.{u} where
  obj := representedTransport cover invariant frame free transitive
  map h := {
    app := fun _ => h.hom
    naturality := by
      intro s t a
      simp only [representedTransport_map]
      exact h.comm ((D).map a) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The geometric functor agrees naturally with precomposition by the
functor of deck displacements. -/
def suspensionComparison :
    suspensionTransport cover invariant frame free transitive ≅
      (Action.functorCategoryEquivalence ComplexManifold.{u} Γ).functor ⋙
        (CategoryTheory.Functor.whiskeringLeft _ _ _).obj D :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun _ => Iso.refl M.V) (by
    intro s t a
    change (representedTransport cover invariant frame free transitive M).map a ≫ 𝟙 _ =
      𝟙 _ ≫ (M.ρ ((D).map a)).asHom
    rw [Category.comp_id, Category.id_comp, representedTransport_map])) (by intro M N h; ext; rfl)

/-- For a simply connected regular cover the geometric suspension followed
by holomorphic transport gives an equivalence with representations. -/
def suspensionRepresentationEquivalence [Nonempty S] [SimplyConnectedSpace E] :
    Action ComplexManifold.{u} Γ ≌ (FundamentalGroupoid S ⥤ ComplexManifold.{u}) :=
  let eqv := (Action.functorCategoryEquivalence ComplexManifold.{u} Γ).trans
    (Equivalence.congrLeft (E := ComplexManifold.{u}) (D).asEquivalence.symm)
  eqv.changeFunctor (suspensionComparison cover invariant frame free transitive).symm

end NonlinearHodge.PaperGeometry.Suspension
