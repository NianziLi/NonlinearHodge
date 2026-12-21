import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Basic
import NonlinearBKNMorphism.Geometry.KahlerFibrations.FiberKahlerDescent

/-!
Li–Sheng, arXiv:2602.13838v3, Definition 5.20
(`def:admissible_flat_morphism`).

We use faithful closed linear presentations of complex reductive algebraic
groups, the project's complex manifolds and Kähler tensors, and the path
model of the universal cover. The parent application is Proposition
`prop:faithful_functor`. Closure under composition and compatibility with
the Higgs operators remain separate assertions.
-/

noncomputable section

namespace NzLean.NonlinearHarmonicMetrics.Definition520

open NonlinearHodge.PaperGeometry
open scoped Manifold

universe u

/-- The general linear group of the standard complex vector space. -/
abbrev LinearUnits (n : ℕ) := (Module.End ℂ (Fin n → ℂ))ˣ

/-- Coordinates of a matrix together with its inverse. The equations
AB = BA = 1 give the closed affine presentation of GL(n). -/
abbrev Slot (n : ℕ) := Bool × Fin n × Fin n

def entries {n : ℕ} (g : LinearUnits n) (i : Slot n) : ℂ :=
  let A : Module.End ℂ (Fin n → ℂ) :=
    if i.1 then g.val else (g⁻¹).val
  A (fun j => if j = i.2.2 then 1 else 0) i.2.1

/-- Common zero locus in GL(n) of all polynomial equations valid on A. -/
def zarClosure {n : ℕ} (A : Set (LinearUnits n)) : Set (LinearUnits n) :=
  {g | ∀ P : MvPolynomial (Slot n) ℂ,
    (∀ h ∈ A, MvPolynomial.eval (entries h) P = 0) →
      MvPolynomial.eval (entries g) P = 0}

def IsUnipotent {n : ℕ} (g : LinearUnits n) : Prop :=
  ∃ m : ℕ, (g.val - 1) ^ m = 0

/-- Triviality of the unipotent radical, tested on connected closed
normal unipotent subgroups. This criterion applies also to disconnected
complex algebraic groups. The radical of the identity component is
normalized by the entire group. -/
def TrivialUnipotentRadical {n : ℕ} (L : Set (LinearUnits n)) : Prop :=
  ∀ U : Subgroup (LinearUnits n),
    (U : Set (LinearUnits n)) ⊆ L →
    zarClosure (U : Set (LinearUnits n)) = (U : Set (LinearUnits n)) →
    IsConnected (Set.image (entries (n := n)) (U : Set (LinearUnits n))) →
    (∀ g ∈ L, ∀ h ∈ U, g * h * g⁻¹ ∈ U) →
    (∀ h ∈ U, IsUnipotent h) →
    ∀ h ∈ U, h = 1

/-- A complex reductive group in a faithful algebraic matrix presentation.
Its complex Lie group structure is induced by the closed complex matrix
subgroup. Connectedness is imposed separately on the endpoints. -/
structure ReductiveGroup where
  n : ℕ
  subgroup : Subgroup (LinearUnits n)
  closed : zarClosure (subgroup : Set (LinearUnits n)) =
    (subgroup : Set (LinearUnits n))
  reductive : TrivialUnipotentRadical (subgroup : Set (LinearUnits n))

namespace ReductiveGroup

abbrev Points (G : ReductiveGroup) := ↥(G.subgroup)

def coord (G : ReductiveGroup) (g : G.Points) : Slot G.n → ℂ :=
  entries g.1

/-- Reductivity of a representation means reductivity of its Zariski
closure, computed in the fixed faithful algebraic presentation. -/
def ReductiveRep (G : ReductiveGroup) {Γ : Type u} [Group Γ]
    (ρ : Γ →* G.Points) : Prop :=
  TrivialUnipotentRadical
    (zarClosure (n := G.n) (Set.range (fun γ : Γ => (ρ γ).1)))

/-- Regularity in the natural affine algebraic structures. Each target
coordinate pulls back to a polynomial in the source matrix and inverse
matrix coordinates. -/
def Algebraic (H G : ReductiveGroup) (p : H.Points →* G.Points) : Prop :=
  ∀ i : Slot G.n, ∃ P : MvPolynomial (Slot H.n) ℂ,
    ∀ h : H.Points, G.coord (p h) i = MvPolynomial.eval (H.coord h) P

/-- Real tangent vectors at the identity in ambient matrix coordinates. -/
def Tangent (G : ReductiveGroup) (A : Set G.Points)
    (v : Slot G.n → ℂ) : Prop :=
  ∃ c : ℝ → G.Points, c 0 = 1 ∧ (∀ t, c t ∈ A) ∧
    HasDerivAt (fun t : ℝ => G.coord (c t)) v 0

/-- Compactness and the real-form condition 𝔤 = 𝔨 ⊕ i𝔨 over ℝ.
The subgroup used below is the stabilizer of the Kähler tensor. -/
def CompactRealForm (G : ReductiveGroup) (K : Set G.Points) : Prop :=
  IsCompact (Set.image G.coord K) ∧
  (∀ v : Slot G.n → ℂ, G.Tangent Set.univ v ↔
    ∃ x y : Slot G.n → ℂ, G.Tangent K x ∧ G.Tangent K y ∧
      v = x + Complex.I • y) ∧
  (∀ v : Slot G.n → ℂ, G.Tangent K v →
    G.Tangent K (Complex.I • v) → v = 0)

end ReductiveGroup

/-- Objects of the fundamental groupoid are the points of S. Writing the
basepoint this way lets us use the same path classes for π₁ and the cover. -/
structure KahlerBase where
  S : ComplexManifold.{u}
  s₀ : FundamentalGroupoid S.carrier
  connected : ConnectedSpace S.carrier
  compact : CompactSpace S.carrier
  kahler : ∃ ω : SuspendedMetric.Tensor S, SuspendedMetric.Kahler S ω

namespace KahlerBase

open CategoryTheory

/-- The group of based homotopy classes of loops. -/
abbrev PiOne (B : KahlerBase.{u}) := Aut B.s₀

/-- The path-class model of the universal cover with variable endpoint. -/
abbrev Cover (B : KahlerBase.{u}) :=
  Σ s : FundamentalGroupoid B.S.carrier, (B.s₀ ⟶ s)

/-- Inverse precomposition gives the left deck action with the categorical
automorphism multiplication convention. -/
def deck (B : KahlerBase.{u}) (γ : B.PiOne) (p : B.Cover) : B.Cover := by
  obtain ⟨_, invPath, _, _⟩ := γ
  exact ⟨p.1, invPath ≫ p.2⟩

end KahlerBase

/-- Evaluation of a biholomorphism in the project's manifold category.
The forward arrow is extracted using the automorphism constructor used
by `ComplexManifold.automorphismOfInverse`. -/
def evalAut (Y : ComplexManifold.{u}) (a : CategoryTheory.Aut Y) :
    Y.carrier → Y.carrier := by
  obtain ⟨f, _, _, _⟩ := a
  exact ComplexManifold.HolomorphicMap.toFun f

/-- Joint holomorphy, tested on local holomorphic parametrizations of the
matrix subgroup and the fiber. These include the local coordinates of the
product complex manifold. -/
def HolomorphicAction (G : ReductiveGroup) (Y : ComplexManifold.{u})
    (a : G.Points →* CategoryTheory.Aut Y) : Prop :=
  ∀ (d : ℕ) (U : Set (Fin d → ℂ)), IsOpen U →
    ∀ (g : (Fin d → ℂ) → G.Points) (y : (Fin d → ℂ) → Y.carrier),
      DifferentiableOn ℂ (fun z => G.coord (g z)) U →
      MDifferentiableOn 𝓘(ℂ, (Fin d → ℂ)) 𝓘(ℂ, Y.model) y U →
      MDifferentiableOn 𝓘(ℂ, (Fin d → ℂ)) 𝓘(ℂ, Y.model)
        (fun z => evalAut Y (a (g z)) (y z)) U

/-- The stabilizer equation is equality of the pulled-back Hermitian
tensor with the original tensor, using the actual complex differential. -/
def metricStabilizer (G : ReductiveGroup) (Y : ComplexManifold.{u})
    (a : G.Points →* CategoryTheory.Aut Y) (ω : SuspendedMetric.Tensor Y) :
    Set G.Points :=
  {g | ∀ (y : Y.carrier) (v w : Y.model),
    let f := evalAut Y (a g)
    let D := SuspendedMetric.jac Y f y
    ω.eval (f y, D v, D w) = ω.eval (y, v, w)}

/-- A fixed reductive presentation of Kähler type from Definition 5.20.
The faithful holomorphic action of the connected group has image in
Aut₀(Y). The metric condition implements Assumption `ass:finite_dim`. -/
structure ReductiveOfKahlerType (B : KahlerBase.{u}) where
  Y : ComplexManifold.{u}
  G : ReductiveGroup
  connected : IsConnected (Set.range G.coord)
  action : G.Points →* CategoryTheory.Aut Y
  faithful : Function.Injective action
  holomorphic : HolomorphicAction G Y action
  hasMetric : ∃ ω : SuspendedMetric.Tensor Y,
    SuspendedMetric.Kahler Y ω ∧
      G.CompactRealForm (metricStabilizer G Y action ω)
  ρ : B.PiOne →* G.Points
  reductive : G.ReductiveRep ρ

variable {B : KahlerBase.{u}}

namespace ReductiveOfKahlerType

def act (X : ReductiveOfKahlerType B) (g : X.G.Points) :
    X.Y.carrier → X.Y.carrier :=
  evalAut X.Y (X.action g)

/-- The simultaneous deck and monodromy identification. -/
def diagonal (X : ReductiveOfKahlerType B)
    (p q : B.Cover × X.Y.carrier) : Prop :=
  ∃ γ : B.PiOne, q = (B.deck γ p.1, X.act (X.ρ γ) p.2)

/-- The underlying quotient of the suspension S̃ ×_ρ Y. -/
abbrev Total (X : ReductiveOfKahlerType B) := Quot X.diagonal

def bracket (X : ReductiveOfKahlerType B) (s : B.Cover) (y : X.Y.carrier) :
    X.Total :=
  Quot.mk X.diagonal (s, y)

theorem same_endpoint (X : ReductiveOfKahlerType B)
    (p q : B.Cover × X.Y.carrier) (h : X.diagonal p q) :
    p.1.1 = q.1.1 := by
  unfold diagonal at h
  obtain ⟨γ, rfl⟩ := h
  rfl

def projection (X : ReductiveOfKahlerType B) :
    X.Total → FundamentalGroupoid B.S.carrier :=
  Quot.lift (fun p : B.Cover × X.Y.carrier => p.1.1) X.same_endpoint

end ReductiveOfKahlerType

/-- The reference-fiber description of a fiberwise holomorphic flat
morphism. The following descent constructs its map on the suspensions. -/
structure FlatMorphism (X₁ X₂ : ReductiveOfKahlerType B) where
  ψ : ComplexManifold.HolomorphicMap X₁.Y X₂.Y
  equivariant : ∀ (γ : B.PiOne) (y : X₁.Y.carrier),
    ψ (X₁.act (X₁.ρ γ) y) = X₂.act (X₂.ρ γ) (ψ y)

variable {X₁ X₂ : ReductiveOfKahlerType B}

theorem FlatMorphism.respects (F : FlatMorphism X₁ X₂)
    (p q : B.Cover × X₁.Y.carrier) (h : X₁.diagonal p q) :
    X₂.bracket p.1 (F.ψ p.2) = X₂.bracket q.1 (F.ψ q.2) := by
  unfold ReductiveOfKahlerType.diagonal at h
  obtain ⟨γ, rfl⟩ := h
  have h' : X₂.diagonal (p.1, F.ψ p.2)
      (B.deck γ p.1, F.ψ (X₁.act (X₁.ρ γ) p.2)) :=
    ⟨γ, Prod.ext rfl (F.equivariant γ p.2)⟩
  exact Quot.sound h'

def FlatMorphism.onTotal (F : FlatMorphism X₁ X₂) : X₁.Total → X₂.Total :=
  Quot.lift (fun p : B.Cover × X₁.Y.carrier =>
    X₂.bracket p.1 (F.ψ p.2)) F.respects

/-- The formula for F on representatives in Definition 5.20. -/
theorem FlatMorphism.onTotal_bracket (F : FlatMorphism X₁ X₂)
    (s : B.Cover) (y : X₁.Y.carrier) :
    F.onTotal (X₁.bracket s y) = X₂.bracket s (F.ψ y) := rfl

theorem FlatMorphism.overBase (F : FlatMorphism X₁ X₂) (x : X₁.Total) :
    X₂.projection (F.onTotal x) = X₁.projection x := by
  refine Quot.inductionOn x ?_
  intro p
  rfl

/-- Definition 5.20. The auxiliary reductive group H may be disconnected.
Its representation and both algebraic projection homomorphisms are
existential witnesses, so they contribute no data to the morphism F. -/
def IsAdmissible (F : FlatMorphism X₁ X₂) : Prop :=
  ∃ (H : ReductiveGroup) (σ : B.PiOne →* H.Points)
    (p₁ : H.Points →* X₁.G.Points) (p₂ : H.Points →* X₂.G.Points),
    H.ReductiveRep σ ∧
    H.Algebraic X₁.G p₁ ∧ H.Algebraic X₂.G p₂ ∧
    p₁.comp σ = X₁.ρ ∧ p₂.comp σ = X₂.ρ ∧
    ∀ (h : H.Points) (y : X₁.Y.carrier),
      F.ψ (X₁.act (p₁ h) y) = X₂.act (p₂ h) (F.ψ y)

end NzLean.NonlinearHarmonicMetrics.Definition520

end
