import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedHiggsProductFrames
import ComplexFiberBundle.Geometry.HarmonicMetrics.PrincipalAssociatedFunctor

/-! # The Simpson functor from atlases of principal trivializations -/

noncomputable section
open CategoryTheory
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

universe u
variable {Γ E : Type u} [Group Γ] [MulAction Γ E] (R : Groups Γ)
variable {S : ComplexManifold.{u}} {T G : Object R → ComplexManifold.{u}}
local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)

variable [∀ A, Group (G A).carrier] [∀ A, LieGroup J(G A) ⊤ (G A).carrier]
  [∀ A : Object R, MulAction (G A).carrier A.fiber.carrier]

local instance : ∀ A, Bracket (G A).model (G A).model :=
  fun A => AssociatedHiggs.groupTangentBracket (G A)

variable (charts : ∀ A : Object R, AssociatedHiggs.PrincipalProductAtlas S (T A) (G A) A.fiber)
  (actHol : ∀ A : Object R, ContMDiff (J(G A).prod J(A.fiber)) J(A.fiber) ⊤
    (fun p : (G A).carrier × A.fiber.carrier => p.1 • p.2))
  (ident : ∀ A, Suspended R E A ≃ (T A).carrier)

abbrev atlasesFromPrincipal (A : Object R) : AssociatedHiggs.Atlas S (T A) (G A).model :=
  (charts A).toAtlas (actHol A)

variable (base : E → S.carrier)
  (proj_mk : ∀ (A : Object R) (e : E) (y : A.fiber.carrier),
    (charts A).projection (ident A (Quotient.mk _ (e,y))) = base e)
  (common : ∀ {A B : Object R} (f : A ⟶ B) x, Nonempty (PrincipalComparison R (atlasesFromPrincipal R charts actHol) ident f x))

/-- Object fields are constructed from the principal Higgs coefficients and
the action. Admissible arrows use the same maps of the suspensions. -/
abbrev simpsonFromProductAtlases : Object R ⥤ HiggsMorphisms.Object S :=
  assembledFunctor R (atlasesFromPrincipal R charts actHol) ident base proj_mk @common

theorem simpsonFromProductAtlases_faithful (e : E) (free : ∀ γ : Γ, γ • e = e → γ = 1) :
    (simpsonFromProductAtlases R charts actHol ident base proj_mk @common).Faithful :=
  assembledFunctor_faithful R (atlasesFromPrincipal R charts actHol) ident base proj_mk @common e free

end NonlinearHodge.PaperGeometry.AdmissiblePresentations
