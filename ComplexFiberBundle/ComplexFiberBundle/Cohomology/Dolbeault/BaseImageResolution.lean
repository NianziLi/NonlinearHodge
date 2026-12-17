import ComplexFiberBundle.Geometry.AtiyahClass.BaseCurvatureObstruction
import ComplexFiberBundle.Cohomology.KodairaSpencer.ExtNaturality
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Images

/-! # The relative image resolution over the base -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace NonlinearHodge.PaperGeometry.BaseObstruction

section Image
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (T : ShortComplex C)

/-- End a left-exact complex in the sheaf image of its last map. -/
def imageSequence : ShortComplex C :=
  ShortComplex.mk T.f (factorThruImage T.g) (by
    apply (cancel_mono (image.ι T.g)).1
    simp [Category.assoc])

def imageInclusion : imageSequence T ⟶ T where
  τ₁ := 𝟙 _
  τ₂ := 𝟙 _
  τ₃ := image.ι _
  comm₁₂ := by simp [imageSequence]
  comm₂₃ := by simp [imageSequence]

theorem imageSequence_shortExact (ht : T.Exact) (hm : Mono T.f) :
    (imageSequence T).ShortExact := by
  let ι := imageInclusion T
  haveI : Epi ι.τ₁ := inferInstanceAs (Epi (𝟙 _))
  haveI : IsIso ι.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  haveI : Mono ι.τ₃ := inferInstanceAs (Mono (image.ι T.g))
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono ι).2 ht) hm
    (inferInstanceAs (Epi (factorThruImage T.g)))

variable {T} {A : ShortComplex C} (hA : A.ShortExact) (φ : A ⟶ T)

private def lastImageMap : A.X₃ ⟶ image T.g := by
  haveI := hA.epi_g
  haveI : Epi (image.ι A.g) := epi_of_epi_fac (image.fac A.g)
  haveI : IsIso (image.ι A.g) := isIso_of_mono_of_epi _
  exact inv (image.ι A.g) ≫ image.map (Arrow.homMk' φ.τ₂ φ.τ₃ φ.comm₂₃)

theorem lastImageMap_fac : lastImageMap hA φ ≫ image.ι T.g = φ.τ₃ := by
  haveI := hA.epi_g
  haveI : Epi (image.ι A.g) := epi_of_epi_fac (image.fac A.g)
  haveI : IsIso (image.ι A.g) := isIso_of_mono_of_epi _
  simp [lastImageMap, Category.assoc, image.map_homMk'_ι]

def comparisonToImage : A ⟶ imageSequence T where
  τ₁ := φ.τ₁
  τ₂ := φ.τ₂
  τ₃ := lastImageMap hA φ
  comm₁₂ := φ.comm₁₂
  comm₂₃ := by
    apply (cancel_mono (image.ι T.g)).1
    change (φ.τ₂ ≫ factorThruImage T.g) ≫ image.ι T.g =
      (A.g ≫ lastImageMap hA φ) ≫ image.ι T.g
    rw [Category.assoc, image.fac, Category.assoc, lastImageMap_fac, φ.comm₂₃]

end Image

end NonlinearHodge.PaperGeometry.BaseObstruction
