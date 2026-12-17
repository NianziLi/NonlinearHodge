import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonSmoothFiniteCovers
import ComplexFiberBundle.Geometry.HarmonicMetrics.HarmonicHiggsComparison

/-! # Identifying the induced and independently chosen Higgs bundles -/

noncomputable section

set_option quotPrecheck false

open CategoryTheory MeasureTheory

namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

open HiggsMorphisms

universe u

variable {Γ E : Type u} [Group Γ] [MulAction Γ E] [TopologicalSpace E]
  [ContinuousConstSMul Γ E] (R : Groups Γ)
variable {S : ComplexManifold.{u}} {p : E → S.carrier} (cover : IsCoveringMap p)
  (inv : ∀ (g : Γ) (e : E), p (g • e) = p e)
  (free : ∀ (e : E) (g h : Γ), g • e = h • e → g = h)
  (onto : Function.Surjective p) (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b)
  [∀ A : Object R, Nonempty A.fiber.carrier]
variable (obj : Object R → HiggsMorphisms.Object S)
  (identify : ∀ A : Object R, Suspended R E A ≃ₜ (obj A).total.carrier)
  (over : ∀ (A : Object R) (e : E) (y : A.fiber.carrier),
    (obj A).projection (identify A (Quotient.mk _ (e,y))) = p e)

local instance inducedEndpointDeckAction (A : Object R) : MulAction Γ A.fiber.carrier := deckAction R A

variable (K : Subgroup Γ) [K.FiniteIndex]
local notation "Cov" => (Suspension.subgroupBaseManifold cover inv free K onto transitive)
local notation "D(" A ")" => onIntermediateCover R cover inv free onto transitive obj identify over K A

/-- A Higgs realization induced by a common reduction, with the
independence isomorphism to the chosen endpoint on the same
restricted suspension. -/
structure InducedEndpoint (A : Object R) where
  induced : HiggsMorphisms.Object Cov
  points : (D(A)).total.carrier ≃ₜ induced.total.carrier
  comparison : induced ≅ D(A)
  comparison_on_points : ∀ z, comparison.hom.map (points z) = z

variable {R cover inv free onto transitive obj identify over K}
variable {A B : Object R}

private theorem InducedEndpoint.inverse_on_points
    (P : InducedEndpoint R cover inv free onto transitive obj identify over K A)
    (z : (D(A)).total.carrier) :
    P.comparison.inv.map z = P.points z := by
  have hz := P.comparison_on_points z
  have he := congrArg (fun f : P.induced ⟶ P.induced => f.map (P.points z))
    P.comparison.hom_inv_id
  change P.comparison.inv.map (P.comparison.hom.map (P.points z)) = P.points z at he
  rwa [hz] at he

variable (f : A ⟶ B)
local notation "mapK" => (show (D(A)).total.carrier → (D(B)).total.carrier from
  Suspension.mapFiber (Γ := K) (E := E) f.map (fun h => equivariant_monodromy R f.admissible h.val))

/-- The actual suspended map written on the induced endpoint
realizations. -/
def inducedSuspensionMap
    (P : InducedEndpoint R cover inv free onto transitive obj identify over K A)
    (Q : InducedEndpoint R cover inv free onto transitive obj identify over K B)
    (x : P.induced.total.carrier) : Q.induced.total.carrier :=
  Q.points (mapK (P.points.symm x))

/-- Transport of the Higgs arrow through the independence isomorphisms
gives precisely the original arrow between the chosen pullbacks. -/
theorem commonHarmonicComparison_of_inducedEndpoints
    (P : InducedEndpoint R cover inv free onto transitive obj identify over K A)
    (Q : InducedEndpoint R cover inv free onto transitive obj identify over K B)
    (F : P.induced ⟶ Q.induced)
    (onPoints : ∀ x, F.map x = inducedSuspensionMap f P Q x) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  refine ⟨K,inferInstance,P.comparison.inv ≫ F ≫ Q.comparison.hom,?_⟩
  intro x
  change Q.comparison.hom.map (F.map (P.comparison.inv.map x)) = mapK x
  rw [P.inverse_on_points, onPoints, inducedSuspensionMap, P.points.symm_apply_apply]
  exact Q.comparison_on_points _

/-- The common smooth principal frames need only present the operators
induced by the common reduction. This theorem identifies the chosen
operators afterwards and descends the same underlying map. -/
theorem commonHarmonicComparison_of_inducedFrames
    (P : InducedEndpoint R cover inv free onto transitive obj identify over K A)
    (Q : InducedEndpoint R cover inv free onto transitive obj identify over K B)
    (frames : ∀ x : P.induced.total.carrier, ∃ (H : ComplexManifold.{u})
      (ψ : ComplexManifold.HolomorphicMap A.fiber B.fiber),
      Nonempty (SmoothPrincipalMapAt (H := H) (inducedSuspensionMap f P Q) x ψ)) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  let F : P.induced ⟶ Q.induced :=
    { map := ⟨inducedSuspensionMap f P Q, fun x => by
        obtain ⟨H,ψ,⟨frame⟩⟩ := frames x
        exact frame.holomorphicAt⟩
      over := by
        intro x
        obtain ⟨z,rfl⟩ := P.points.surjective x
        have hP := P.comparison.hom.over (P.points z)
        rw [P.comparison_on_points] at hP
        have hQ := Q.comparison.hom.over (Q.points (mapK z))
        rw [Q.comparison_on_points] at hQ
        change Q.induced.projection (Q.points (mapK (P.points.symm (P.points z)))) =
          P.induced.projection (P.points z)
        rw [P.points.symm_apply_apply,← hP,← hQ]
        induction z using Quotient.inductionOn with
        | _ a => rfl
      intertwines := fun x b => by
        obtain ⟨H,ψ,⟨frame⟩⟩ := frames x
        exact frame.intertwines b }
  exact commonHarmonicComparison_of_inducedEndpoints f P Q F (fun _ => rfl)


section HarmonicHom

open AssociatedHiggs

variable {X : ComplexManifold.{u}} {L W V I : Type u}
  [NormedAddCommGroup L] [NormedSpace ℂ L] [Bracket L L]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [AddCommGroup V] [Module ℂ V]
  [CompactSpace S.carrier]
  [MeasurableSpace (Suspension.subgroupBaseManifold cover inv free K onto transitive).carrier]
  [BorelSpace (Suspension.subgroupBaseManifold cover inv free K onto transitive).carrier]

/-- An endpoint comparison from Proposition 5.19, using the integrated
Higgs equations for the flat identity section. The identification of
the chosen endpoint with its associated-bundle realization is on the
same points of the restricted suspension. -/
def InducedEndpoint.ofHarmonicHom
    (P : Atlas Cov X L) (Q : Atlas Cov (D(A)).total L)
    (canonical : AssociatedHiggs.object Q ≅ D(A))
    (onPoints : ∀ y, canonical.hom.map y = y)
    (e : X.carrier ≃ₜ (D(A)).total.carrier)
    (isOver : ∀ x, Q.projection (e x) = P.projection x)
    (D₁ D₂ φ₁ φ₂ : PrincipalCoefficients Cov L)
    (frames : ∀ x, Nonempty (CommonReductionFrameAt (W := W) P Q e D₁ D₂ φ₁ φ₂ x))
    (reverseFrames : ∀ y, Nonempty (CommonReductionFrameAt (W := W) Q P e.symm D₂ D₁ φ₂ φ₁ y))
    (dρ : L →ₗ[ℂ] Module.End ℂ V) (faithful : Function.Injective dρ)
    (μ : Measure (Cov).carrier) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (U : I → Set (Cov).carrier) (covers : ∀ x, ∃ i, x ∈ U i)
    (dbarSq higgsSq : (Cov).carrier → ℝ)
    (hdbar : Continuous dbarSq) (hhiggs : Continuous higgsSq)
    (pdbar : ∀ x, 0 ≤ dbarSq x) (phiggs : ∀ x, 0 ≤ higgsSq x)
    (dbarZero : ∀ i x, x ∈ U i → dbarSq x = 0 → ∀ b,
      SimpsonReduction.homOperator dρ (D₁ x b) (D₂ x b) LinearMap.id = 0)
    (higgsZero : ∀ i x, x ∈ U i → higgsSq x = 0 → ∀ b,
      SimpsonReduction.homOperator dρ (φ₁ x b) (φ₂ x b) LinearMap.id = 0)
    (bochner : ∫ x, (dbarSq x + higgsSq x) ∂μ = 0) :
    InducedEndpoint R cover inv free onto transitive obj identify over K A where
  induced := AssociatedHiggs.object P
  points := e.symm
  comparison := by
    letI := Suspension.subgroupBase_compactSpace cover inv free K onto transitive
    exact (isoOfHarmonicHomIdentityIntegral P Q e isOver D₁ D₂ φ₁ φ₂ frames reverseFrames
      dρ faithful μ U covers dbarSq higgsSq hdbar hhiggs pdbar phiggs dbarZero higgsZero bochner).trans canonical
  comparison_on_points x := by
    change canonical.hom.map (e (e.symm x)) = x
    rw [e.apply_symm_apply,onPoints]

end HarmonicHom

variable (frames : ∀ {A B : Object R} (f : A ⟶ B),
  ∃ (K : Subgroup Γ) (fin : K.FiniteIndex), letI := fin
    ∃ (P : InducedEndpoint R cover inv free onto transitive obj identify over K A)
      (Q : InducedEndpoint R cover inv free onto transitive obj identify over K B),
      ∀ x : P.induced.total.carrier, ∃ (H : ComplexManifold.{u})
        (ψ : ComplexManifold.HolomorphicMap A.fiber B.fiber),
        Nonempty (SmoothPrincipalMapAt (H := H) (inducedSuspensionMap f P Q) x ψ))

include frames in
private theorem comparisonFromInducedFrames {A B : Object R} (f : A ⟶ B) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  obtain ⟨K,fin,P,Q,h⟩ := frames f
  letI := fin
  exact commonHarmonicComparison_of_inducedFrames f P Q h

/-- The faithful functor with the two comparisons of Proposition 5.19
performed after constructing the arrow on the common reduction. -/
abbrev simpsonFromInducedReductions : Object R ⥤ HiggsMorphisms.Object S :=
  simpsonFromFiniteCovers R cover inv free onto transitive obj identify over
    (fun f => comparisonFromInducedFrames frames f)

theorem simpsonFromInducedReductions_faithful (e : E) :
    (simpsonFromInducedReductions (R := R) (cover := cover) (inv := inv)
      (free := free) (onto := onto) (transitive := transitive) (obj := obj)
      (identify := identify) (over := over) @frames).Faithful :=
  simpsonFromFiniteCovers_faithful R cover inv free onto transitive obj identify over
    (fun f => comparisonFromInducedFrames frames f) e

end NonlinearHodge.PaperGeometry.AdmissiblePresentations

