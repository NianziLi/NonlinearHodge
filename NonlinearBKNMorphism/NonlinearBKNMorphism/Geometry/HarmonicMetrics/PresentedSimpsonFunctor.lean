import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdmissiblePresentations
import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsMorphisms
import NonlinearBKNMorphism.Geometry.Suspension.Suspension

/-! # The faithful Simpson functor on admissible presented flat bundles

The analytic input supplies the Higgs structure on the same suspended
total space and the common harmonic comparison on a cover for each arrow.
-/

noncomputable section
namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

open CategoryTheory
universe u
variable {Γ E : Type u} [Group Γ] [MulAction Γ E] (R : Groups Γ)

def deckAction (A : Object R) : MulAction Γ A.fiber.carrier :=
  MulAction.compHom A.fiber.carrier (R.ρ A.i)

abbrev Suspended (E : Type u) [MulAction Γ E] (A : Object R) :=
  @Suspension.Total Γ E A.fiber.carrier _ _ (deckAction R A)

def suspendedMap {A B : Object R} (f : A ⟶ B) : Suspended R E A → Suspended R E B := by
  letI := deckAction R A
  letI := deckAction R B
  exact Suspension.mapFiber f.map (equivariant_monodromy R f.admissible)

theorem suspendedMap_id (A : Object R) (q : Suspended R E A) :
    suspendedMap R (𝟙 A) q = q := Quotient.inductionOn q fun _ => rfl

theorem suspendedMap_comp {A B C : Object R} (f : A ⟶ B) (g : B ⟶ C) (q : Suspended R E A) :
    suspendedMap R (f ≫ g) q = suspendedMap R g (suspendedMap R f q) :=
  Quotient.inductionOn q fun _ => rfl

/-- Equality of suspended maps detects the original fiber map since deck
transformations act freely at a point of the covering space. -/
theorem suspendedMap_injective {A B : Object R} (e : E) (free : ∀ γ : Γ, γ • e = e → γ = 1) :
    Function.Injective (suspendedMap (E := E) R (A := A) (B := B)) := by
  intro f g h
  apply Hom.ext
  intro y
  have he := congrFun h (Quotient.mk _ (e,y))
  obtain ⟨γ, hγ⟩ := Quotient.exact he
  change (γ • e, (R.ρ B.i γ) • g.map y) = (e, f.map y) at hγ
  have eg : γ = 1 := free _ (congrArg Prod.fst hγ)
  simpa [eg] using (congrArg Prod.snd hγ).symm

variable {S : ComplexManifold.{u}}
variable (objectMap : Object R → HiggsMorphisms.Object S)
variable (identify : ∀ A, Suspended R E A ≃ (objectMap A).total.carrier)

/-- After identifying the common smooth total spaces, the underlying
function is the same map of suspensions on every representative. -/
def higgsUnderlying {A B : Object R} (f : A ⟶ B) :
    (objectMap A).total.carrier → (objectMap B).total.carrier :=
  identify B ∘ suspendedMap R f ∘ (identify A).symm

variable (comparison : ∀ {A B : Object R} (f : A ⟶ B),
    HiggsMorphisms.LocalComparison (objectMap A) (objectMap B)
      (higgsUnderlying R objectMap identify f))

def simpsonFunctor : Object R ⥤ HiggsMorphisms.Object S :=
  HiggsMorphisms.correspondence objectMap (higgsUnderlying R objectMap identify) comparison
    (fun A x => (congrArg (identify A) (suspendedMap_id R A ((identify A).symm x))).trans
      ((identify A).apply_symm_apply x))
    (fun {A B D} f g x => by
      simp [higgsUnderlying, suspendedMap_comp])

theorem simpsonFunctor_faithful (e : E) (free : ∀ γ : Γ, γ • e = e → γ = 1) :
    (simpsonFunctor R objectMap identify comparison).Faithful := by
  apply HiggsMorphisms.correspondence_faithful
  intro A B f g equal
  apply suspendedMap_injective R e free
  funext q
  apply (identify B).injective
  have h := congrFun equal (identify A q)
  simpa [higgsUnderlying] using h

end NonlinearHodge.PaperGeometry.AdmissiblePresentations
