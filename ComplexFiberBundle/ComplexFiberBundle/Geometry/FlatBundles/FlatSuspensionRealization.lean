import ComplexFiberBundle.Geometry.Suspension.SuspensionGeometricCategory

/-! # Realization of flat product morphisms on the quotient complex manifolds -/

noncomputable section
open CategoryTheory
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.Suspension.FlatSuspension

universe u
variable {Γ E : Type u} [Group Γ] [TopologicalSpace E] [MulAction Γ E]
variable {S : ComplexManifold.{u}} (p : E → S.carrier) (inv : ∀ a : Γ, ∀ e : E, p (a • e) = p e)
  (X Y : FlatSuspension Γ E)

def projection :=
  letI := actionOnPoints X.representation
  project (Y := X.representation.V.carrier) p inv

theorem Hom.projects (f : X.Hom Y) (v : X.Space) :
    Y.projection p inv (f.toFun v) = X.projection p inv v := by
  induction v using Quotient.inductionOn with
  | h z =>
    obtain ⟨U,_,ha,h,hh⟩ := f.localProduct z.1
    change Y.projection p inv (f.toFun (X.point z.1 z.2)) = p z.1
    rw [hh _ ha]
    rfl

def SmoothAction (X : FlatSuspension Γ E) : Prop :=
  ∀ a : Γ, ContMDiff 𝓘(ℂ,X.representation.V.model) 𝓘(ℂ,X.representation.V.model) ⊤
    (X.representation.ρ a).asHom.toFun

variable [TopologicalSpace Γ] [DiscreteTopology Γ] (hp : Continuous p) (A : DeckAtlas p inv)

private def continuousAction (X : FlatSuspension Γ E) :
    letI := actionOnPoints X.representation
    ContinuousConstSMul Γ X.representation.V.carrier := by
  letI := actionOnPoints X.representation
  exact ⟨fun a => (X.representation.ρ a).asHom.holomorphic.continuous⟩

variable [Nonempty X.representation.V.carrier] [Nonempty Y.representation.V.carrier]

/-- The complex manifold underlying the suspension object. -/
def manifold (hX : X.SmoothAction) : ComplexManifold.{u} :=
  letI := actionOnPoints X.representation
  letI := continuousAction X
  A.complexManifold (M := S) (N := X.representation.V) p inv hp hX

/-- Every flat chart morphism on the quotient is a genuine holomorphic map
on its total complex manifold. Its underlying function is the original map. -/
def Hom.holomorphicMap [ConnectedSpace E] (free : ∀ (e : E) (a : Γ), a • e = e → a = 1)
    (hX : X.SmoothAction) (hY : Y.SmoothAction) (f : X.Hom Y) :
    X.manifold p inv hp A hX ⟶ Y.manifold p inv hp A hY := by
  letI := actionOnPoints X.representation
  letI := actionOnPoints Y.representation
  letI := continuousAction X
  letI := continuousAction Y
  refine ⟨f.toFun, ?_⟩
  obtain ⟨m,hm⟩ := exists_equivariant free f
  have eqv (a : Γ) (y : X.representation.V.carrier) : m.hom.toFun (a • y) = a • m.hom.toFun y :=
    congrArg (fun k : X.representation.V ⟶ Y.representation.V => k.toFun y) (m.comm a)
  rw [← hm]
  exact (A.holomorphicMapFiber (M := S) p inv hp hX hY m.hom eqv).holomorphic

@[simp] theorem Hom.holomorphicMap_apply [ConnectedSpace E]
    (free : ∀ (e : E) (a : Γ), a • e = e → a = 1)
    (hX : X.SmoothAction) (hY : Y.SmoothAction) (f : X.Hom Y) (z : X.Space) :
    (f.holomorphicMap p inv X Y hp A free hX hY).toFun z = f.toFun z := rfl

end NonlinearHodge.PaperGeometry.Suspension.FlatSuspension
