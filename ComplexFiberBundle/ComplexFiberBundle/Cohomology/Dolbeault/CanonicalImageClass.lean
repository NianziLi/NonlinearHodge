import ComplexFiberBundle.Cohomology.Dolbeault.CanonicalImageTheorem
import ComplexFiberBundle.Cohomology.Dolbeault.ImageClassBijective

/-! # Signed realization on all degree-one classes of the local-image complex

The first term of the truncated image complex already consists of forms with
local primitives. Every class in its global quotient therefore has a locally
exact representative. -/

noncomputable section

open TopologicalSpace CategoryTheory
open scoped Manifold ContDiff Topology NonlinearHodge.PaperGeometry.Theorem35

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V) (hinv : k.InverseHolomorphic)

local notation "D" => k.imageDbarData hinv
local notation "C" => k.imageCalculus hinv
local notation "I" => Calculus.ImageAnalysis.inputs (k.imageCalculus hinv) (k.imageCalculusAnalysis hinv)

local instance canonicalImageClass_hasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

/-- Every global cohomology class in the image complex has a locally exact
representative, by the definition of its degree-one terms. -/
theorem canonicalImage_mem_range (c : GlobalDolbeault.H1 D) :
    c ∈ Set.range (fun s => GlobalDolbeault.classOf D ((I).asClosed s)) := by
  induction c using Quotient.inductionOn with
  | _ r =>
    let s : (I).imageResolution.closed.sections ⊤ := ⟨r.val.val, r.val.property⟩
    refine ⟨s, congrArg (GlobalDolbeault.classOf D) ?_⟩
    exact Subtype.ext (Subtype.ext ((I).asClosed_val s))

/-- The full global quotient of the truncated image complex, identified
with the domain of the signed boundary construction. -/
def canonicalImageRangeEquiv : GlobalDolbeault.H1 D ≃
    Set.range (fun s => GlobalDolbeault.classOf D ((I).asClosed s)) where
  toFun c := ⟨c, k.canonicalImage_mem_range hinv c⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem canonicalImageShortExact : (I).imageResolution.shortComplex.ShortExact :=
  (I).imageShortExact (k.holomorphic_of_dbar (C).inverseHol (C).dbar (C).coordinateLaw
    (k.imageCalculusAnalysis hinv).smoothMatrix)

/-- Signed Dolbeault comparison on the full quotient of the image complex. -/
def canonicalSignedImageClass (c : GlobalDolbeault.H1 D) :
    Sheaf.H.{u+1} k.holomorphicSequence.coefficient.sheaf 1 :=
  (I).imageClass (k.canonicalImageShortExact hinv) (k.canonicalImageRangeEquiv hinv c)

theorem canonicalSignedImageClass_injective :
    Function.Injective (k.canonicalSignedImageClass hinv) :=
  ((I).imageClass_injective (k.canonicalImageShortExact hinv)).comp
    (k.canonicalImageRangeEquiv hinv).injective

theorem canonicalSignedImageClass_bijective
    (acyclic : Subsingleton (Sheaf.H.{u+1} (I).imageResolution.smooth.sheaf 1)) :
    Function.Bijective (k.canonicalSignedImageClass hinv) :=
  ((I).imageClass_bijective (k.canonicalImageShortExact hinv) acyclic).comp
    (k.canonicalImageRangeEquiv hinv).bijective

/-- The signed comparison as an equivalence with the tensor-coefficient
sheaf cohomology in Theorem 3.5. -/
def canonicalSignedImageTensorEquiv
    (acyclic : Subsingleton (Sheaf.H.{u+1} (I).imageResolution.smooth.sheaf 1)) :
    GlobalDolbeault.H1 D ≃ Sheaf.H.{u+1} k.holomorphicSequence.tensorCoefficient.sheaf 1 :=
  (Equiv.ofBijective (k.canonicalSignedImageClass hinv)
    (k.canonicalSignedImageClass_bijective hinv acyclic)).trans
      k.holomorphicSequence.toTensorH1.toEquiv

/-- The original extension class is the signed realization of the actual
global curvature class, transported to the paper's tensor coefficients. -/
theorem theorem_3_5_signed_image (nabla : (C).PureConnection) :
    (C).extensionClass = k.holomorphicSequence.toTensorH1
      (k.canonicalSignedImageClass hinv (GlobalDolbeault.classOf D ((C).curvature nabla))) :=
  k.theorem_3_5_canonical_image hinv nabla

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
