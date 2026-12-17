import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonFromProductAtlases
import ComplexFiberBundle.Geometry.HiggsBundles.SubgroupHiggsPullback

/-! # The faithful functor using the common finite covers of §5.22 -/

noncomputable section
open CategoryTheory Set Topology
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

universe u
variable {Γ E : Type u} [Group Γ] [MulAction Γ E] [TopologicalSpace E]
  [ContinuousConstSMul Γ E] (R : Groups Γ)
variable {S : ComplexManifold.{u}} {p : E → S.carrier} (cover : IsCoveringMap p)
variable (inv : ∀ (g : Γ) (e : E), p (g • e) = p e)
variable (free : ∀ (e : E) (g h : Γ), g • e = h • e → g = h)
variable (onto : Function.Surjective p)
variable (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b)
variable [∀ A : Object R, Nonempty A.fiber.carrier]

local instance (A : Object R) : MulAction Γ A.fiber.carrier := deckAction R A

local instance (A : Object R) : ContinuousConstSMul Γ A.fiber.carrier where
  continuous_const_smul g := (A.holomorphicAction (R.ρ A.i g)).continuous

variable (obj : Object R → HiggsMorphisms.Object S)
variable (identify : ∀ A : Object R, Suspended R E A ≃ₜ (obj A).total.carrier)
variable (over : ∀ (A : Object R) (e : E) (y : A.fiber.carrier),
  (obj A).projection (identify A (Quotient.mk _ (e,y))) = p e)

/-- The original Higgs object restricted to a particular intermediate cover. -/
abbrev onIntermediateCover (H : Subgroup Γ) [H.FiniteIndex] (A : Object R) :
    HiggsMorphisms.Object (Suspension.subgroupBaseManifold cover inv free H onto transitive) :=
  Suspension.subgroupHiggs cover inv free H onto transitive (obj A) (identify A) (over A)

/-- For an admissible arrow, the analytic comparison on a common harmonic
reduction must give a Higgs morphism on the two pullbacks. Its underlying
map is the original equivariant fiber map on the restricted suspension. -/
def CommonHarmonicComparison {A B : Object R} (f : A ⟶ B) : Prop :=
  ∃ (H : Subgroup Γ) (hH : H.FiniteIndex),
    letI := hH
    ∃ F' : HiggsMorphisms.Hom (onIntermediateCover R cover inv free onto transitive obj identify over H A)
        (onIntermediateCover R cover inv free onto transitive obj identify over H B),
      ∀ z, F'.map z = Suspension.mapFiber (Γ := H) (E := E) f.map
        (fun g => equivariant_monodromy R f.admissible g.val) z

theorem commonHarmonicComparison_descends {A B : Object R} (f : A ⟶ B)
    (comparison : CommonHarmonicComparison R cover inv free onto transitive obj identify over f) :
    HiggsMorphisms.LocalComparison (obj A) (obj B)
      (higgsUnderlying R obj (fun A => (identify A).toEquiv) f) := by
  obtain ⟨H,hH,F',hF'⟩ := comparison
  letI := hH
  exact Suspension.subgroupHiggs_comparison cover inv free H onto transitive
    (obj A) (obj B) (identify A) (identify B) (over A) (over B)
    f.map (equivariant_monodromy R f.admissible) F' hF'

variable (compare : ∀ {A B : Object R} (f : A ⟶ B),
  CommonHarmonicComparison R cover inv free onto transitive obj identify over f)

/-- The functor from admissible presentations when the classical principal
construction supplies the object atlases and each common harmonic comparison. -/
abbrev simpsonFromFiniteCovers : Object R ⥤ HiggsMorphisms.Object S :=
  simpsonFunctor R obj (fun A => (identify A).toEquiv)
    (fun f => commonHarmonicComparison_descends R cover inv free onto transitive obj identify over f (compare f))

theorem simpsonFromFiniteCovers_faithful (e : E) :
    (simpsonFromFiniteCovers R cover inv free onto transitive obj identify over @compare).Faithful :=
  simpsonFunctor_faithful R obj (fun A => (identify A).toEquiv)
    (fun f => commonHarmonicComparison_descends R cover inv free onto transitive obj identify over f (compare f))
    e (fun γ h => free e γ 1 (h.trans (one_smul Γ e).symm))

end NonlinearHodge.PaperGeometry.AdmissiblePresentations
