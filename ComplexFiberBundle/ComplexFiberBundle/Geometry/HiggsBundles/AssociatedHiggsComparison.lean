import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedHiggsGluing
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative
import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultGraphComplexStructure

/-! # Independence of the associated Higgs structure in common principal frames -/

noncomputable section
open CategoryTheory Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AssociatedHiggs

universe u
variable {S X Y : ComplexManifold.{u}}
  {L W : Type u} [NormedAddCommGroup L] [NormedSpace ℂ L] [Bracket L L]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]

local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)
local instance realModel (M : ComplexManifold.{u}) : NormedSpace ℝ M.model :=
  NormedSpace.restrictScalars ℝ ℂ M.model
local instance towerModel (M : ComplexManifold.{u}) : IsScalarTower ℝ ℂ M.model :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

abbrev PrincipalCoefficients (S : ComplexManifold.{u}) (L : Type u) :=
  S.carrier → S.model → L

variable (P : Atlas S X L) (Q : Atlas S Y L) (e : X.carrier ≃ₜ Y.carrier)
  (D₁ D₂ φ₁ φ₂ : PrincipalCoefficients S L)

/-- The two total-space atlases are expressed in one differentiable
principal frame. The Dolbeault coefficient determines the local real
complex structure, and the Higgs coefficient determines the vector in the
Lie algebra before applying the fiber action. -/
structure CommonReductionFrameAt (x : X.carrier) where
  realSource : X.model → S.model × W
  targetChart : S.model × W → Y.model
  sourceDerivative : (S.model × W) ≃L[ℝ] X.model
  targetDerivative : (S.model × W) →L[ℝ] Y.model
  source_differentiates : HasFDerivAt realSource sourceDerivative.symm.toContinuousLinearMap
    (extChartAt J(X) x x)
  target_differentiates : HasFDerivAt targetChart targetDerivative (realSource (extChartAt J(X) x x))
  represents : writtenInExtChartAt J(X) J(Y) x (e : X.carrier → Y.carrier) =ᶠ[𝓝 (extChartAt J(X) x x)]
    targetChart ∘ realSource
  verticalAction : L → W
  source_vertical (v : W) : sourceDerivative (0,Complex.I • v) = Complex.I • sourceDerivative (0,v)
  target_vertical (v : W) : targetDerivative (0,Complex.I • v) = Complex.I • targetDerivative (0,v)
  source_graph (b : S.model) :
    sourceDerivative (b,0) + Complex.I • sourceDerivative (Complex.I • b,0) +
      (2 : ℝ) • sourceDerivative (0,verticalAction (D₁ (P.projection x) b)) = 0
  target_graph (b : S.model) :
    targetDerivative (b,0) + Complex.I • targetDerivative (Complex.I • b,0) +
      (2 : ℝ) • targetDerivative (0,verticalAction (D₂ (Q.projection (e x)) b)) = 0
  sourceFrame : P.Index
  targetFrame : Q.Index
  source_mem : x ∈ P.patch sourceFrame
  target_mem : e x ∈ Q.patch targetFrame
  source_higgs (b : S.model) : P.principal sourceFrame (P.projection x) b = φ₁ (P.projection x) b
  target_higgs (b : S.model) : Q.principal targetFrame (Q.projection (e x)) b = φ₂ (Q.projection (e x)) b
  orbit_represents :
    (e : X.carrier → Y.carrier) ∘ P.orbit sourceFrame x =ᶠ[𝓝 (0 : L)] Q.orbit targetFrame (e x)

variable {P Q e D₁ D₂ φ₁ φ₂}

/-- Equality of the principal Dolbeault coefficients makes the
comparison map holomorphic, by its real chart derivative. -/
theorem CommonReductionFrameAt.holomorphicAt {x : X.carrier}
    (C : CommonReductionFrameAt (W := W) P Q e D₁ D₂ φ₁ φ₂ x)
    (over : Q.projection (e x) = P.projection x) (hD : D₁ = D₂) :
    MDifferentiableAt J(X) J(Y) (e : X.carrier → Y.carrier) x :=
  mdifferentiableAt_of_common_real_coordinates e.continuous.continuousAt
    C.realSource C.targetChart C.sourceDerivative C.targetDerivative
    (dolbeaultGraphComplexStructure (C.verticalAction ∘ D₁ (P.projection x)))
    C.source_differentiates C.target_differentiates C.represents
    (maps_dolbeaultGraphComplexStructure C.sourceDerivative.toContinuousLinearMap
      (C.verticalAction ∘ D₁ (P.projection x)) C.source_vertical C.source_graph)
    (by
      have h : D₁ (P.projection x) = D₂ (Q.projection (e x)) := by rw [over,hD]
      rw [h]
      exact maps_dolbeaultGraphComplexStructure C.targetDerivative
        (C.verticalAction ∘ D₂ (Q.projection (e x))) C.target_vertical C.target_graph)

/-- Equality of the principal Higgs coefficients implies equality of the
associated fields under the derivative of that same comparison. -/
theorem CommonReductionFrameAt.intertwines {x : X.carrier}
    (C : CommonReductionFrameAt (W := W) P Q e D₁ D₂ φ₁ φ₂ x)
    (over : Q.projection (e x) = P.projection x) (hφ : φ₁ = φ₂)
    (hol : MDifferentiableAt J(X) J(Y) (e : X.carrier → Y.carrier) x) (b : S.model) :
    mfderiv J(X) J(Y) (e : X.carrier → Y.carrier) x (theta P x b) = theta Q (e x) b := by
  have h₀ := P.atZero C.sourceFrame x C.source_mem
  have hf : MDifferentiableAt J(X) J(Y) (e : X.carrier → Y.carrier)
      (P.orbit C.sourceFrame x 0) := h₀.symm ▸ hol
  have der := C.orbit_represents.mfderiv_eq (I := 𝓘(ℂ,L)) (I' := J(Y))
  rw [mfderiv_comp 0 hf (P.orbitHol C.sourceFrame x C.source_mem), h₀] at der
  rw [theta_in_frame P C.sourceFrame C.source_mem, theta_in_frame Q C.targetFrame C.target_mem]
  change mfderiv J(X) J(Y) (e : X.carrier → Y.carrier) x
    (mfderiv 𝓘(ℂ,L) J(X) (P.orbit C.sourceFrame x) 0 (P.principal C.sourceFrame (P.projection x) b)) =
    mfderiv 𝓘(ℂ,L) J(Y) (Q.orbit C.targetFrame (e x)) 0
      (Q.principal C.targetFrame (Q.projection (e x)) b)
  have h : φ₂ (Q.projection (e x)) b = φ₁ (P.projection x) b := by rw [over,hφ]
  rw [C.source_higgs b,C.target_higgs b,h]
  exact congrArg (fun T : L →L[ℂ] Y.model => T (φ₁ (P.projection x) b)) der

/-- Equal principal operators identify the two realized Higgs objects by
the comparison of their underlying smooth total spaces. -/
def homOfEqualPrincipalCoefficients
    (over : ∀ x, Q.projection (e x) = P.projection x)
    (frames : ∀ x, Nonempty (CommonReductionFrameAt (W := W) P Q e D₁ D₂ φ₁ φ₂ x))
    (equal : D₁ = D₂ ∧ φ₁ = φ₂) : HiggsMorphisms.Hom (object P) (object Q) where
  map := ⟨e, fun x => (frames x).some.holomorphicAt (over x) equal.1⟩
  over := over
  intertwines x b :=
    (frames x).some.intertwines (over x) equal.2 ((frames x).some.holomorphicAt (over x) equal.1) b

/-- Comparing in both directions gives a Higgs isomorphism with the
prescribed underlying identification and its inverse. -/
def isoOfEqualPrincipalCoefficients
    (over : ∀ x, Q.projection (e x) = P.projection x)
    (frames : ∀ x, Nonempty (CommonReductionFrameAt (W := W) P Q e D₁ D₂ φ₁ φ₂ x))
    (reverseFrames : ∀ y, Nonempty (CommonReductionFrameAt (W := W) Q P e.symm D₂ D₁ φ₂ φ₁ y))
    (equal : D₁ = D₂ ∧ φ₁ = φ₂) : object P ≅ object Q where
  hom := homOfEqualPrincipalCoefficients over frames equal
  inv := homOfEqualPrincipalCoefficients
    (fun y => by simpa only [Homeomorph.apply_symm_apply] using (over (e.symm y)).symm)
    reverseFrames ⟨equal.1.symm,equal.2.symm⟩
  hom_inv_id := HiggsMorphisms.Hom.ext fun x => e.symm_apply_apply x
  inv_hom_id := HiggsMorphisms.Hom.ext fun y => e.apply_symm_apply y

/-- The objectwise independence isomorphisms are natural when both
Simpson functors use the same original maps. The naturality law is checked
on the original suspension points. -/
def naturalIsoOfUnderlyingMaps {C : Type*} [Category C]
    (F G : C ⥤ HiggsMorphisms.Object S)
    (T : C → Type u) (map : ∀ {A B : C}, (A ⟶ B) → T A → T B)
    (a : ∀ A, T A ≃ (F.obj A).total.carrier)
    (b : ∀ A, T A ≃ (G.obj A).total.carrier)
    (compare : ∀ A, F.obj A ≅ G.obj A)
    (compare_on_points : ∀ A z, (compare A).hom.map (a A z) = b A z)
    (mappedF : ∀ {A B : C} (f : A ⟶ B) z, (F.map f).map (a A z) = a B (map f z))
    (mappedG : ∀ {A B : C} (f : A ⟶ B) z, (G.map f).map (b A z) = b B (map f z)) :
    F ≅ G :=
  NatIso.ofComponents compare (fun {A B} f => by
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨z,rfl⟩ := (a A).surjective x
    change (compare B).hom.map ((F.map f).map (a A z)) =
      (G.map f).map ((compare A).hom.map (a A z))
    rw [mappedF,compare_on_points,compare_on_points,mappedG])

end NonlinearHodge.PaperGeometry.AssociatedHiggs
