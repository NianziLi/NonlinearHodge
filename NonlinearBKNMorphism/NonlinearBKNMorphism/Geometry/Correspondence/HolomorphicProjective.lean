import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveMonodromy
import NonlinearBKNMorphism.Geometry.Correspondence.PlotRepresentation

/-!
# The adjoint representation of a holomorphic projective action

The representative matrices need not vary continuously.  Their common
scalar factors cancel in conjugation, and local holomorphic lifts give
the holomorphicity of the resulting linear representation.
-/

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open LinearSlice AffineCoordinates Equivariance JointAuxiliary
open scoped Topology
open Filter

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I : Type} [Fintype I] {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}
  {c : Coordinates L.Y I}

/-- A projective action with local holomorphic lifts along every holomorphic
plot.  No continuous choice of global representatives is required. -/
structure HolomorphicProjectiveAction (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I) where
  matrix : L.G.Points → (I → ℂ) ≃ₗ[ℂ] (I → ℂ)
  represents : ∀ g y, ∃ a : ℂ, a ≠ 0 ∧
    matrix g (c.lift y).ofLp = a • (c.lift (L.act g y)).ofLp
  product : ∀ g h, ∃ a : ℂ, a ≠ 0 ∧ ∀ v, matrix (g*h) v = a • matrix g (matrix h v)
  localLift : ∀ (d : ℕ) (p : (Fin d → ℂ) → L.G.Points),
    Differentiable ℂ (L.G.coord ∘ p) → ∀ z : Fin d → ℂ,
    ∃ M : (Fin d → ℂ) → (I → ℂ) ≃ₗ[ℂ] (I → ℂ),
      DifferentiableAt ℂ (fun t => (M t).toLinearMap.toContinuousLinearMap) z ∧
      ∀ᶠ t in 𝓝 z, ∃ a : ℂ, a ≠ 0 ∧ ∀ v, M t v = a • matrix (p t) v

namespace HolomorphicProjectiveAction

local notation "E" => (I → ℂ)
local notation "EndE" => ((I → ℂ) →L[ℂ] (I → ℂ))

variable (r : HolomorphicProjectiveAction L c)

/-- Forget the embedded manifold and keep the projective representation. -/
def toPlotRepresentation : PlotRepresentation L I :=
  ⟨r.matrix,r.product,r.localLift⟩

def adjointRep : L.G.Points →* Module.End ℂ EndE :=
  r.toPlotRepresentation.adjointRep

theorem adjoint_apply (g : L.G.Points) (A : EndE) (v : E) :
    r.adjointRep g A v = r.matrix g (A ((r.matrix g).symm v)) := rfl

theorem holomorphic (d : ℕ) (p : (Fin d → ℂ) → L.G.Points)
    (hp : Differentiable ℂ (L.G.coord ∘ p)) (A : EndE) :
    Differentiable ℂ (fun z => r.adjointRep (p z) A) :=
  r.toPlotRepresentation.holomorphic d p hp A

/-- Evaluation at w followed by reading the i-th coordinate. -/
def read (w : E) (i : I) : EndE →ₗ[ℂ] ℂ :=
  PlotRepresentation.read w i

theorem coefficient (v w : E) (i j : I) (g : L.G.Points) :
    read w i (r.adjointRep g ((ContinuousLinearMap.proj j).smulRight v)) =
      r.matrix g v i * (r.matrix g).symm w j :=
  r.toPlotRepresentation.coefficient v w i j g

/-- Transfer regularity of coefficients on endomorphisms to the affine
charts of the given homogeneous embedding. -/
def toProjectiveAction_of_regular
    (h : ∀ (ℓ : EndE →ₗ[ℂ] ℂ) (A : EndE),
      IsPoly L.G.coord (fun g => ℓ (r.adjointRep g A))) :
    ProjectiveAction L c where
  matrix := r.matrix
  represents := r.represents
  adjoint v w i j := by
    simp_rw [← r.coefficient]
    exact h _ _

/-- The compact real form supplied by the metric gives global polynomial
coefficients for conjugation. -/
theorem regular_coeff (ℓ : EndE →ₗ[ℂ] ℂ) (A : EndE) :
    IsPoly L.G.coord (fun g => ℓ (r.adjointRep g A)) :=
  r.toPlotRepresentation.regular_coeff ℓ A

/-- Projective linear actions with local holomorphic matrix lifts have
polynomial adjoint coordinates in the original affine presentation. -/
def toProjectiveAction : ProjectiveAction L c :=
  r.toProjectiveAction_of_regular r.regular_coeff

theorem adjoint (v w : E) (i j : I) :
    IsPoly L.G.coord (fun g => r.matrix g v i * (r.matrix g).symm w j) :=
  r.toProjectiveAction.adjoint v w i j

include r in
theorem regular : RegularOrbits (L := L) c :=
  r.toProjectiveAction.regular

end HolomorphicProjectiveAction

open Graphs.Suspension
attribute [local instance] projRealModel projRealTower underlying

variable {J : Type} [Fintype J] {M : ReductiveOfKahlerType K}
  {d : Coordinates M.Y J} [CompactSpace L.Y.carrier] [Nonempty L.Y.carrier]
  [Nonempty M.Y.carrier]

/-- The projective case of the equivalence, from holomorphic matrix
lifts without a separate polynomiality assumption. -/
def holomorphicProjectiveEquiv (a : HolomorphicProjectiveAction L c)
    (b : HolomorphicProjectiveAction M d) :
    Admissible.Hom L M ≃ PathCover.FlatMaps L M :=
  projectiveEquiv a.toProjectiveAction b.toProjectiveAction

theorem holomorphicProjective_onTotal (a : HolomorphicProjectiveAction L c)
    (b : HolomorphicProjectiveAction M d) (f : Admissible.Hom L M) (x : L.Total) :
    (holomorphicProjectiveEquiv a b f).val.map ((PathCover.atlas K).identity L x) =
      (PathCover.atlas K).identity M (f.val.onTotal x) := rfl

end NonlinearBKNMorphism.ProjectiveMonodromy
