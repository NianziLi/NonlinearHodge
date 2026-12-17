import ComplexFiberBundle.Geometry.HarmonicMetrics.HarmonicHomIntegral
import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedHiggsComparison
import ComplexFiberBundle.Geometry.HarmonicMetrics.PresentedSimpsonFunctor

/-! # The harmonic Hom argument for realized associated Higgs bundles -/

noncomputable section
open CategoryTheory MeasureTheory

namespace NonlinearHodge.PaperGeometry.AssociatedHiggs

universe u
variable {S X Y : ComplexManifold.{u}}
  {L W V I : Type u} [NormedAddCommGroup L] [NormedSpace ℂ L] [Bracket L L]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [AddCommGroup V] [Module ℂ V]
  [CompactSpace S.carrier] [MeasurableSpace S.carrier] [BorelSpace S.carrier]

/-- The integrated Bochner identity for the flat identity section yields
the Higgs isomorphism whose underlying map is the original identification
of the two realizations. The analytic ingredients are the Bochner
identity and the common smooth principal frames with their chart data. -/
def isoOfHarmonicHomIdentityIntegral
    (P : Atlas S X L) (Q : Atlas S Y L) (e : X.carrier ≃ₜ Y.carrier)
    (over : ∀ x, Q.projection (e x) = P.projection x)
    (D₁ D₂ φ₁ φ₂ : PrincipalCoefficients S L)
    (frames : ∀ x, Nonempty (CommonReductionFrameAt (W := W) P Q e D₁ D₂ φ₁ φ₂ x))
    (reverseFrames : ∀ y, Nonempty (CommonReductionFrameAt (W := W) Q P e.symm D₂ D₁ φ₂ φ₁ y))
    (dρ : L →ₗ[ℂ] Module.End ℂ V) (faithful : Function.Injective dρ)
    (μ : Measure S.carrier) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (U : I → Set S.carrier) (covers : ∀ x, ∃ i, x ∈ U i)
    (dbarSq higgsSq : S.carrier → ℝ)
    (hdbar : Continuous dbarSq) (hhiggs : Continuous higgsSq)
    (pdbar : ∀ x, 0 ≤ dbarSq x) (phiggs : ∀ x, 0 ≤ higgsSq x)
    (dbarZero : ∀ i x, x ∈ U i → dbarSq x = 0 → ∀ b,
      SimpsonReduction.homOperator dρ (D₁ x b) (D₂ x b) LinearMap.id = 0)
    (higgsZero : ∀ i x, x ∈ U i → higgsSq x = 0 → ∀ b,
      SimpsonReduction.homOperator dρ (φ₁ x b) (φ₂ x b) LinearMap.id = 0)
    (bochner : ∫ x, (dbarSq x + higgsSq x) ∂μ = 0) : object P ≅ object Q :=
  isoOfEqualPrincipalCoefficients over frames reverseFrames
    (SimpsonReduction.eq_of_harmonicHom_identity_integral μ dρ faithful U covers
      D₁ D₂ φ₁ φ₂ dbarSq higgsSq hdbar hhiggs pdbar phiggs dbarZero higgsZero bochner)

end NonlinearHodge.PaperGeometry.AssociatedHiggs

namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

open CategoryTheory

universe u
variable {Γ E : Type u} [Group Γ] [MulAction Γ E] (R : Groups Γ)
variable {S : ComplexManifold.{u}}

/-- The independence isomorphisms for the associated Higgs objects give a
natural isomorphism of the two Simpson functors, on every admissible map. -/
def simpsonFunctor_naturalIso
    (obj₁ obj₂ : Object R → HiggsMorphisms.Object S)
    (identify₁ : ∀ A, Suspended R E A ≃ (obj₁ A).total.carrier)
    (identify₂ : ∀ A, Suspended R E A ≃ (obj₂ A).total.carrier)
    (compare₁ : ∀ {A B : Object R} (f : A ⟶ B),
      HiggsMorphisms.LocalComparison (obj₁ A) (obj₁ B) (higgsUnderlying R obj₁ identify₁ f))
    (compare₂ : ∀ {A B : Object R} (f : A ⟶ B),
      HiggsMorphisms.LocalComparison (obj₂ A) (obj₂ B) (higgsUnderlying R obj₂ identify₂ f))
    (iso : ∀ A, obj₁ A ≅ obj₂ A)
    (onPoints : ∀ A z, (iso A).hom.map (identify₁ A z) = identify₂ A z) :
    simpsonFunctor R obj₁ identify₁ @compare₁ ≅ simpsonFunctor R obj₂ identify₂ @compare₂ :=
  AssociatedHiggs.naturalIsoOfUnderlyingMaps
    (simpsonFunctor R obj₁ identify₁ @compare₁) (simpsonFunctor R obj₂ identify₂ @compare₂)
    (Suspended R E) (suspendedMap R) identify₁ identify₂ iso onPoints
    (fun {A B} f z => by
      change identify₁ B (suspendedMap R f ((identify₁ A).symm (identify₁ A z))) =
        identify₁ B (suspendedMap R f z)
      rw [Equiv.symm_apply_apply])
    (fun {A B} f z => by
      change identify₂ B (suspendedMap R f ((identify₂ A).symm (identify₂ A z))) =
        identify₂ B (suspendedMap R f z)
      rw [Equiv.symm_apply_apply])

end NonlinearHodge.PaperGeometry.AdmissiblePresentations
