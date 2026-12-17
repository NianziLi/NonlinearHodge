import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.Analysis.Complex.Basic

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Proposition 5.23(ii), line 2061.
We isolate the closed incidence condition for two orbit maps. Products
are formed in schemes over Spec ℂ, retaining their algebraic Zariski topology.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open MonObj MonoidalCategory CartesianMonoidalCategory

namespace ComplexFiberBundle.Geometry.FlatBundles
namespace OrbitIncidence

abbrev baseScheme : Scheme.{0} := Spec (.of ℂ)

abbrev ComplexScheme := Over baseScheme

abbrev pointSource : ComplexScheme := Over.mk (𝟙 baseScheme)

/-- Complex points are sections of the structure morphism. -/
abbrev ComplexPoint (X : ComplexScheme) := pointSource ⟶ X

/-- The finite type and reducedness conditions on the underlying scheme
of an algebraic group. The base is the spectrum of a field. -/
def ReducedFiniteType (X : ComplexScheme) : Prop :=
  AlgebraicGeometry.IsReduced X.left ∧ LocallyOfFiniteType X.hom ∧
    CompactSpace X.left

/-- The ample line bundle criterion for quasi-projectivity, written in
local trivializations. The affine opens U i are the nonvanishing loci of
sections s i of a common positive power, and r i j represents s j / s i.
The last identity gives the transition cocycle and, with k = i, the
inverse transition functions on overlaps. -/
def HasAmpleSections (X : Scheme.{0}) : Prop :=
  ∃ (n : ℕ) (U : Fin n → X.Opens)
    (r : ∀ i : Fin n, Fin n → X.presheaf.obj (Opposite.op (U i))),
    (⨆ i, U i) = ⊤ ∧
    (∀ i, IsAffineOpen (U i)) ∧
    (∀ i, r i i = 1) ∧
    (∀ i j, X.basicOpen (r i j) = U i ⊓ U j) ∧
    ∀ (i j k : Fin n) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j),
      X.presheaf.map (homOfLE hi).op (r i k) =
        X.presheaf.map (homOfLE hi).op (r i j) *
          X.presheaf.map (homOfLE hj).op (r j k)

def SmoothQuasiProjective (Y : ComplexScheme) : Prop :=
  Smooth Y.hom ∧ LocallyOfFiniteType Y.hom ∧ HasAmpleSections Y.left

/-- An action morphism over ℂ with the group action identities on all
scheme-valued points. The multiplication is that of the group object G. -/
structure AlgebraicAction (G Y : ComplexScheme) [GrpObj G] where
  act : G ⨯ Y ⟶ Y
  one_act : ∀ (T : ComplexScheme) (u : T ⟶ 𝟙_ ComplexScheme) (y : T ⟶ Y),
    prod.lift (u ≫ η[G]) y ≫ act = y
  mul_act : ∀ (T : ComplexScheme) (g h : T ⟶ G) (y : T ⟶ Y),
    prod.lift (lift g h ≫ μ[G]) y ≫ act =
      prod.lift g (prod.lift h y ≫ act) ≫ act

/-- The scheme point represented by a pair of complex points of the
fiber product over Spec ℂ. -/
def pairPoint {X Y : ComplexScheme} (p : ComplexPoint X × ComplexPoint Y) :
    (X ⨯ Y).left :=
  (prod.lift p.1 p.2).left (IsLocalRing.closedPoint ℂ)

/-- Closed sets in the Zariski topology induced on complex points of
the product scheme. This allows equations involving both factors. -/
def ZariskiClosedPairs {X Y : ComplexScheme}
    (C : Set (ComplexPoint X × ComplexPoint Y)) : Prop :=
  ∃ Z : Set (X ⨯ Y).left, IsClosed Z ∧
    C = (pairPoint (X := X) (Y := Y)) ⁻¹' Z

/-- A product of algebraic morphisms pulls back Zariski closed sets
of complex points to Zariski closed sets. -/
theorem zariskiClosedPairs_preimage {X₁ X₂ Y₁ Y₂ : ComplexScheme}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    {C : Set (ComplexPoint Y₁ × ComplexPoint Y₂)}
    (hC : ZariskiClosedPairs C) :
    ZariskiClosedPairs {p : ComplexPoint X₁ × ComplexPoint X₂ |
      (p.1 ≫ f₁, p.2 ≫ f₂) ∈ C} := by
  obtain ⟨Z, hZ, rfl⟩ := hC
  let F : X₁ ⨯ X₂ ⟶ Y₁ ⨯ Y₂ := prod.map f₁ f₂
  refine ⟨F.left ⁻¹' Z, hZ.preimage F.left.continuous, ?_⟩
  apply Set.ext
  intro p
  have hp : prod.lift p.1 p.2 ≫ F =
      prod.lift (p.1 ≫ f₁) (p.2 ≫ f₂) := by
    apply prod.hom_ext <;> simp [F]
  change (prod.lift (p.1 ≫ f₁) (p.2 ≫ f₂)).left
      (IsLocalRing.closedPoint ℂ) ∈ Z ↔
    F.left ((prod.lift p.1 p.2).left (IsLocalRing.closedPoint ℂ)) ∈ Z
  rw [← hp] <;> rfl

/-- The structure morphism considered as a morphism over the base. -/
def toBase (X : ComplexScheme) : X ⟶ pointSource :=
  Over.homMk X.hom (Category.comp_id X.hom)

private theorem constant_eval {X Y : ComplexScheme}
    (x : ComplexPoint X) (y : ComplexPoint Y) :
    x ≫ toBase X ≫ y = y := by
  have h : x ≫ toBase X = 𝟙 pointSource := by
    apply (Over.forget baseScheme).map_injective
    exact Over.w x
  rw [← Category.assoc, h, Category.id_comp]

namespace AlgebraicAction

variable {G Y : ComplexScheme} [GrpObj G]

/-- Evaluation of the algebraic action on complex points. -/
def onPoints (A : AlgebraicAction G Y) (g : ComplexPoint G)
    (y : ComplexPoint Y) : ComplexPoint Y :=
  prod.lift g y ≫ A.act

/-- Fixing y gives the algebraic morphism g ↦ (g,y) ↦ g · y. -/
def orbitMap (A : AlgebraicAction G Y) (y : ComplexPoint Y) : G ⟶ Y :=
  prod.lift (𝟙 G) (toBase G ≫ y) ≫ A.act

theorem comp_orbitMap (A : AlgebraicAction G Y)
    (g : ComplexPoint G) (y : ComplexPoint Y) :
    g ≫ A.orbitMap y = A.onPoints g y := by
  unfold orbitMap onPoints
  rw [← Category.assoc]
  apply congrArg (fun k : pointSource ⟶ G ⨯ Y => k ≫ A.act)
  apply prod.hom_ext <;> simp [constant_eval]

end AlgebraicAction
end OrbitIncidence

open OrbitIncidence

/-- Closed incidence conditions on pairs of algebraic orbits.
The proof uses the product of the two orbit morphisms. Smoothness and
quasi-projectivity specify the varieties in the paper and are unnecessary
for the inverse image calculation itself. -/
theorem isZariskiClosed_orbitIncidence
    {G₁ G₂ Y₁ Y₂ : ComplexScheme} [GrpObj G₁] [GrpObj G₂]
    (_hG₁ : ReducedFiniteType G₁) (_hG₂ : ReducedFiniteType G₂)
    (_hY₁ : SmoothQuasiProjective Y₁) (_hY₂ : SmoothQuasiProjective Y₂)
    (A₁ : AlgebraicAction G₁ Y₁) (A₂ : AlgebraicAction G₂ Y₂)
    (y₁ : ComplexPoint Y₁) (y₂ : ComplexPoint Y₂)
    (C : Set (ComplexPoint Y₁ × ComplexPoint Y₂))
    (hC : ZariskiClosedPairs C) :
    ZariskiClosedPairs {p : ComplexPoint G₁ × ComplexPoint G₂ |
      (A₁.onPoints p.1 y₁, A₂.onPoints p.2 y₂) ∈ C} := by
  simpa only [AlgebraicAction.comp_orbitMap] using
    zariskiClosedPairs_preimage (A₁.orbitMap y₁) (A₂.orbitMap y₂) hC

end ComplexFiberBundle.Geometry.FlatBundles
end
