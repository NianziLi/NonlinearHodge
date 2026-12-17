import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy

/-!
Li–Sheng, arXiv:2602.13838v3, Introduction, Definition 1.6
(`def:holomorphic_Higgs_field`), together with the preceding definition
of curvature for a holomorphic splitting of the tangent sequence.

The two object types and their morphisms use the project's complex
manifolds and holomorphic maps. The later Theorem 1.16 (= 6.32) still
requires the geometric construction of the moduli spaces for arbitrary
curve families and the nonabelian Hodge comparison.
-/

namespace NzLean.HiggsBundles.Definition16

open NonlinearHodge.PaperGeometry
open scoped Manifold

universe u

abbrev TangentAt (M : ComplexManifold.{u}) (x : M.carrier) :=
  TangentSpace 𝓘(ℂ, M.model) x

abbrev TangentField (M : ComplexManifold.{u}) :=
  (x : M.carrier) → TangentAt M x

/-- The complex tangent map, with its target fiber at the image point. -/
noncomputable def holDifferential {M N : ComplexManifold.{u}}
    (g : ComplexManifold.HolomorphicMap M N) (x : M.carrier) :
    TangentAt M x →L[ℂ] TangentAt N (g.toFun x) :=
  mfderiv 𝓘(ℂ, M.model) 𝓘(ℂ, N.model) g.toFun x

/-- Coordinate components are obtained by differentiating the chart. -/
noncomputable def chartField (M : ComplexManifold.{u}) (a : M.carrier)
    (v : TangentField M) (z : M.model) : M.model :=
  let e := chartAt M.model a
  let d : M.model →L[ℂ] M.model :=
    mfderiv 𝓘(ℂ, M.model) 𝓘(ℂ, M.model)
      (fun y : M.carrier => e y) (e.symm z)
  d (v (e.symm z))

/-- A field on an open set is tested in the centered chart at each point.
Values of its representative outside the open set are immaterial. -/
def IsHolomorphicOn (M : ComplexManifold.{u}) (v : TangentField M)
    (U : Set M.carrier) : Prop :=
  ∀ x ∈ U, DifferentiableAt ℂ (chartField M x v) (chartAt M.model x x)

/-- The coordinate formula DW(V) - DV(W) for the complex Lie bracket,
transported back by the differential of the inverse chart. -/
noncomputable def fieldBracket (M : ComplexManifold.{u})
    (v w : TangentField M) (x : M.carrier) : TangentAt M x :=
  let e := chartAt M.model x
  let z := e x
  let V := chartField M x v
  let W := chartField M x w
  let d : M.model →L[ℂ] M.model :=
    mfderiv 𝓘(ℂ, M.model) 𝓘(ℂ, M.model)
      (fun y : M.model => e.symm y) z
  d (fderiv ℂ W z (V z) - fderiv ℂ V z (W z))

/-- Unique zero-extended representatives of holomorphic sections on U.
Holomorphicity is required only on U. -/
abbrev HolomorphicSections (M : ComplexManifold.{u}) (U : Set M.carrier) :=
  {v : TangentField M // IsHolomorphicOn M v U ∧
    ∀ x : M.carrier, x ∉ U → v x = 0}

/-- A holomorphic fibration in the paper is a holomorphic submersion. -/
structure HolomorphicFibration (S : ComplexManifold.{u}) where
  X : ComplexManifold.{u}
  f : ComplexManifold.HolomorphicMap X S
  submersive : ∀ x : X.carrier, Function.Surjective (holDifferential f x)

section OverBase

variable {S : ComplexManifold.{u}}

/-- A fiberwise complex-linear map from f*TS to TX. -/
abbrev PullbackForm (p : HolomorphicFibration S) :=
  (x : p.X.carrier) → TangentAt S (p.f.toFun x) →L[ℂ] TangentAt p.X x

noncomputable def onField (p : HolomorphicFibration S) (A : PullbackForm p)
    (v : TangentField S) : TangentField p.X :=
  fun x => A x (v (p.f.toFun x))

/-- The images of local holomorphic frames give the columns of the
bundle map. Thus holomorphicity can be tested on local base fields. -/
def IsHolomorphicForm (p : HolomorphicFibration S) (A : PullbackForm p) : Prop :=
  ∀ (U : Set S.carrier), IsOpen U → ∀ (v : TangentField S),
    IsHolomorphicOn S v U →
      IsHolomorphicOn p.X (onField p A v) (p.f.toFun ⁻¹' U)

/-- The induced action respects restriction to every smaller open set. -/
theorem onField_congr (p : HolomorphicFibration S) (A : PullbackForm p)
    {U : Set S.carrier} {v w : TangentField S}
    (h : ∀ s ∈ U, v s = w s) (x : p.X.carrier) (hx : p.f.toFun x ∈ U) :
    onField p A v x = onField p A w x :=
  congrArg (fun t => A x t) (h (p.f.toFun x) hx)

theorem onField_add (p : HolomorphicFibration S) (A : PullbackForm p)
    (v w : TangentField S) (x : p.X.carrier) :
    onField p A (fun s => v s + w s) x =
      onField p A v x + onField p A w x :=
  map_add (A x) (v (p.f.toFun x)) (w (p.f.toFun x))

/-- In particular this is the O_S-linearity law for holomorphic scalars,
with the scalar pulled back along f on the direct image. -/
theorem onField_smul (p : HolomorphicFibration S) (A : PullbackForm p)
    (a : S.carrier → ℂ) (v : TangentField S) (x : p.X.carrier) :
    onField p A (fun s => a s • v s) x =
      a (p.f.toFun x) • onField p A v x :=
  map_smul (A x) (a (p.f.toFun x)) (v (p.f.toFun x))

/-- A holomorphic splitting with zero curvature on all local
holomorphic vector fields of the base. -/
structure IntegrableHolomorphicConnection (p : HolomorphicFibration S) where
  horizontal : PullbackForm p
  holomorphic : IsHolomorphicForm p horizontal
  splitting : ∀ (x : p.X.carrier) (b : TangentAt S (p.f.toFun x)),
    holDifferential p.f x (horizontal x b) = b
  curvature_zero : ∀ (U : Set S.carrier), IsOpen U →
    ∀ (v w : TangentField S), IsHolomorphicOn S v U →
      IsHolomorphicOn S w U → ∀ x : p.X.carrier, p.f.toFun x ∈ U →
        fieldBracket p.X (onField p horizontal v) (onField p horizontal w) x -
          horizontal x (fieldBracket S v w (p.f.toFun x)) = 0

/-- The pullback description of the O_S-linear Higgs morphism.
Verticality means that its values lie in ker Df = T_{X/S}.
The last equation uses the paper's alternating bracket convention. -/
structure HolomorphicHiggsField (p : HolomorphicFibration S) where
  theta : PullbackForm p
  holomorphic : IsHolomorphicForm p theta
  vertical : ∀ (x : p.X.carrier) (b : TangentAt S (p.f.toFun x)),
    holDifferential p.f x (theta x b) = 0
  bracket_zero : ∀ (U : Set S.carrier), IsOpen U →
    ∀ (v w : TangentField S), IsHolomorphicOn S v U →
      IsHolomorphicOn S w U → ∀ x : p.X.carrier, p.f.toFun x ∈ U →
        fieldBracket p.X (onField p theta v) (onField p theta w) x -
          fieldBracket p.X (onField p theta w) (onField p theta v) x = 0

/-- Sections of the holomorphic direct image of the relative tangent
bundle over U are vertical holomorphic fields over its inverse image. -/
abbrev VerticalSections (p : HolomorphicFibration S) (U : Set S.carrier) :=
  {w : HolomorphicSections p.X (p.f.toFun ⁻¹' U) //
    ∀ x : p.X.carrier, holDifferential p.f x (w.val x) = 0}

/-- The sectionwise Higgs morphism TS(U) → (f_* T_{X/S})(U).
Its restriction, addition and scalar laws are the onField lemmas above. -/
noncomputable def HolomorphicHiggsField.onSections
    {p : HolomorphicFibration S} (H : HolomorphicHiggsField p)
    (U : Set S.carrier) (hU : IsOpen U) (v : HolomorphicSections S U) :
    VerticalSections p U := by
  refine ⟨⟨onField p H.theta v.val,
    ⟨H.holomorphic U hU v.val v.property.1, ?_⟩⟩,
    fun x => H.vertical x (v.val (p.f.toFun x))⟩
  intro x hx
  change H.theta x (v.val (p.f.toFun x)) = 0
  rw [v.property.2 (p.f.toFun x) hx, map_zero]

/-- The same intertwining equation applies to connections and Higgs
fields. The cast identifies the two base tangent fibers using f₂ ∘ F = f₁,
so the right hand side evaluates the pulled-back target form. -/
structure BundleMorphism (p q : HolomorphicFibration S)
    (A : PullbackForm p) (B : PullbackForm q) where
  F : ComplexManifold.HolomorphicMap p.X q.X
  overBase : ∀ x : p.X.carrier, q.f.toFun (F.toFun x) = p.f.toFun x
  intertwines : ∀ (x : p.X.carrier) (v : TangentAt S (p.f.toFun x)),
    holDifferential F x (A x v) =
      B (F.toFun x) (cast (congrArg (TangentAt S) (overBase x).symm) v)

end OverBase

structure FlatHolomorphicBundle (S : ComplexManifold.{u}) where
  fibration : HolomorphicFibration S
  connection : IntegrableHolomorphicConnection fibration

structure NonlinearHiggsBundle (S : ComplexManifold.{u}) where
  fibration : HolomorphicFibration S
  higgs : HolomorphicHiggsField fibration

def FlatHolomorphicBundle.Hom {S : ComplexManifold.{u}}
    (P Q : FlatHolomorphicBundle S) :=
  BundleMorphism P.fibration Q.fibration
    P.connection.horizontal Q.connection.horizontal

def NonlinearHiggsBundle.Hom {S : ComplexManifold.{u}}
    (P Q : NonlinearHiggsBundle S) :=
  BundleMorphism P.fibration Q.fibration P.higgs.theta Q.higgs.theta

/-- Definition 1.6 over S. Each component packages its object type with
its family of morphism types, first flat holomorphic bundles and then
nonlinear Higgs bundles. Completeness is a separate later definition. -/
def bundlesAndMorphisms (S : ComplexManifold.{u}) :
    (Σ T : Type (u + 1), T → T → Type u) ×
    (Σ T : Type (u + 1), T → T → Type u) :=
  (⟨FlatHolomorphicBundle S, FlatHolomorphicBundle.Hom (S := S)⟩,
   ⟨NonlinearHiggsBundle S, NonlinearHiggsBundle.Hom (S := S)⟩)

end NzLean.HiggsBundles.Definition16
