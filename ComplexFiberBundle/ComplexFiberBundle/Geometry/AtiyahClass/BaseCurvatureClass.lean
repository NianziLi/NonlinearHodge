import ComplexFiberBundle.Cohomology.Dolbeault.BaseImageResolution
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultExtension

/-! # Curvature as a connecting class over the base -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace

namespace NonlinearHodge.PaperGeometry.BaseObstruction
open TangentSheaves SheafComparison DolbeaultExtension

universe u
variable {X S : TopCat.{u}} (f : X ⟶ S)

/-- Direct image for the abelian sheaf categories used in sheaf cohomology. -/
abbrev directImage : AbSheaf.{u,u} X ⥤ AbSheaf.{u,u} S :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} f

local instance : (directImage f).PreservesZeroMorphisms where
  map_zero _ _ := rfl

variable {E B W : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  {p : (x : X) → E x →ₗ[ℂ] B x} (D : HolomorphicSequence p)
  (A : Resolution D W)

abbrev relativeImageSequence := imageSequence (A.shortComplex.map (directImage f))

/-- The pushed Dolbeault sequence is left exact. Ending in its sheaf image
gives a short exact sequence without requiring every closed section to have a
primitive on the inverse image of a base neighborhood. -/
theorem relativeImage_shortExact (hA : A.shortComplex.ShortExact) :
    (relativeImageSequence f D A).ShortExact := by
  let F := directImage f
  haveI : PreservesLimits F :=
    inferInstanceAs (PreservesLimits (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f))
  haveI := hA.mono_f
  exact imageSequence_shortExact _ (hA.exact.map_of_mono_of_preservesKernel F hA.mono_f inferInstance)
    (inferInstanceAs (Mono (F.map A.shortComplex.f)))

variable {I : Type*} (L : SaturatedSplittings f D I)
variable (comp : ∀ (V : Opens X) (a : D.ambient.sections V) (b : D.base.sections V),
    D.ambient.pred (fun x => (a.val x).comp (b.val x)))
variable (lift : ∀ x, B x →ₗ[ℂ] E x) (right : ∀ x b, p x (lift x b) = b)
variable (r : Sections A.shortComplex.X₃)
variable (rules : LocalRules A lift right (fun x => r.val ⟨x, trivial⟩))

/-- The horizontal splitting induces a comparison with the image of the
pushed differential; the full fiber over each base point is retained. -/
def relativeComparison : pushedSequence f D ⟶ relativeImageSequence f D A :=
  comparisonToImage (pushed_shortExact f D L comp)
    ((directImage f).mapShortComplex.map (comparison A lift right _ rules))

/-- Curvature section in the base-local image, with the sign convention of
the positive Dolbeault representative. -/
def curvatureSection : Sections (relativeImageSequence f D A).X₃ :=
  -((relativeComparison f D A L comp lift right r rules).τ₃.hom.app (op ⊤) D.identity)

/-- The image section maps to the independently specified curvature form. -/
theorem curvatureSection_spec :
    (Limits.image.ι ((directImage f).map A.dbar)).hom.app (op ⊤)
      (curvatureSection f D A L comp lift right r rules) = r := by
  let φ := ((directImage f).mapShortComplex.map (comparison A lift right _ rules))
  have fac := lastImageMap_fac (pushed_shortExact f D L comp) φ
  have h := congrArg (fun m => m.hom.app (op (⊤ : Opens S)) D.identity) fac
  change (Limits.image.ι ((directImage f).map A.dbar)).hom.app (op ⊤)
      (-((relativeComparison f D A L comp lift right r rules).τ₃.hom.app (op ⊤) D.identity)) = r
  erw [map_neg]
  change (Limits.image.ι ((directImage f).map A.dbar)).hom.app (op ⊤)
      ((relativeComparison f D A L comp lift right r rules).τ₃.hom.app (op ⊤) D.identity) =
      φ.τ₃.hom.app (op ⊤) D.identity at h
  rw [h]
  exact neg_eq_iff_eq_neg.mpr (Subtype.ext (funext (fun x => signedCurvature_id _ _)))

local instance : HasExt.{u+1} (AbSheaf.{u,u} S) := standardHasExt S

/-- The base curvature class, defined on the base by the signed connecting map. -/
def curvatureClass (hA : A.shortComplex.ShortExact) :
    Sheaf.H.{u+1} ((directImage f).obj D.coefficient.sheaf) 1 :=
  boundaryOfSection.{u,u,u+1} (X := S) (S := relativeImageSequence f D A)
    (relativeImage_shortExact f D A hA) (-(curvatureSection f D A L comp lift right r rules))

theorem obstruction_eq_curvatureClass (hA : A.shortComplex.ShortExact) :
    obstruction f D L comp = curvatureClass f D A L comp lift right r rules hA := by
  let φ := relativeComparison f D A L comp lift right r rules
  let h₁ := pushed_shortExact f D L comp
  let h₂ := relativeImage_shortExact f D A hA
  have natural := ExtNaturality.extClass_naturality h₁ h₂ φ
  change h₁.extClass.comp (Ext.mk₀ (𝟙 _)) (add_zero 1) =
    (Ext.mk₀ φ.τ₃).comp h₂.extClass (zero_add 1) at natural
  rw [Ext.comp_mk₀_id] at natural
  let t := (sectionEquiv (pushedSequence f D).X₃).symm D.identity
  have ht : t ≫ φ.τ₃ = (sectionEquiv (relativeImageSequence f D A).X₃).symm
      (-(curvatureSection f D A L comp lift right r rules)) := by
    apply (sectionEquiv (X := (S : Type u)) (relativeImageSequence f D A).X₃).injective
    rw [sectionEquiv_naturality (X := (S : Type u)) (F := (pushedSequence f D).X₃)
      (G := (relativeImageSequence f D A).X₃) t φ.τ₃, Equiv.apply_symm_apply]
    dsimp only [t]
    erw [Equiv.apply_symm_apply]
    exact (neg_neg _).symm
  change (Ext.mk₀ t).comp h₁.extClass (zero_add 1) = _
  erw [natural, Ext.mk₀_comp_mk₀_assoc, ht]
  rfl

theorem curvatureClass_zero_iff (hA : A.shortComplex.ShortExact) :
    curvatureClass f D A L comp lift right r rules hA = 0 ↔ D.HasGlobalSplitting := by
  rw [← obstruction_eq_curvatureClass]
  exact obstruction_zero_iff f D L comp

end NonlinearHodge.PaperGeometry.BaseObstruction
