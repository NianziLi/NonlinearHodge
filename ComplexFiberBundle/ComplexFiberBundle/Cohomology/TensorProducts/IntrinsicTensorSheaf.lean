import ComplexFiberBundle.Cohomology.TensorProducts.IntrinsicTensorSections
import ComplexFiberBundle.Cohomology.Sheaves.HolomorphicModuleSheaf
import ComplexFiberBundle.Cohomology.TensorProducts.TensorSheafification
import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedTensorCoordinates

/-! # The coefficient sheaf as the tensor product of holomorphic module sheaves

The tensor product on X is formed by sheafifying, over the ring of holomorphic
functions, the presheaf of tensor products of sections. The comparison is
pointwise contraction. Local bijectivity follows from the holomorphic tangent
frame of each adapted chart, restricted to its subopens. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold TensorProduct

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open HolomorphicFrames CoverDolbeault

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

local notation "df" => TangentSequence.projection (E := E) (B := B) f
local notation "OX" => scalarRingSheaf E (TopCat.of X)

/-- Holomorphic sections of the pulled cotangent bundle as an O_X-module sheaf. -/
def pulledCotangentModuleSheaf : SheafOfModules OX :=
  regularModuleSheaf E (𝟙 (TopCat.of X)) k.pulledCotangent (fun _ a s =>
    regular_smul_pull (𝟙 (TopCat.of X)) (dualFrames k.baseFrame) mdifferentiable_id a s.property)

/-- Holomorphic sections of ker(df) as an O_X-module sheaf. -/
def verticalModuleSheaf : SheafOfModules OX :=
  regularModuleSheaf E (𝟙 (TopCat.of X)) k.verticalFields (fun _ a s =>
    regular_smul_pull (𝟙 (TopCat.of X)) k.totalFrame mdifferentiable_id a
      (s := fun x => (s.val x).val) s.property)

/-- The very coefficient sheaf of the holomorphic tangent sequence, with its
pointwise O_X-module structure. -/
def coefficientModuleSheaf : SheafOfModules OX :=
  regularModuleSheaf E (𝟙 (TopCat.of X)) k.holomorphicSequence.coefficient (fun _ a s =>
    regular_smul_pull (𝟙 (TopCat.of X)) (homFrames k.baseFrame k.totalFrame) mdifferentiable_id a
      (s := fun x => TangentSheaves.inclusionAt df x.val (s.val x)) s.property)

/-- A morphism out of the tensor *presheaf*, i.e. a natural bilinear
contraction on every open. -/
def tensorContraction :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj k.pulledCotangentModuleSheaf.val k.verticalModuleSheaf.val ⟶
      k.coefficientModuleSheaf.val where
  app O := (ModuleCat.ofHom (k.contractTensor O.unop) :
    ModuleCat.of ↥(holomorphicScalars E O.unop) (k.sectionTensor O.unop) ⟶
      ModuleCat.of ↥(holomorphicScalars E O.unop) (k.holomorphicSequence.coefficient.sections O.unop))
  naturality {D O} h := ModuleCat.MonoidalCategory.tensor_ext (by
    intro q v
    rfl)

/-- The usual sheaf tensor product over the holomorphic functions of X. -/
abbrev cotangentTensorSheaf :=
  TensorSheafification.tensorSheaf (OX).property k.pulledCotangentModuleSheaf.val k.verticalModuleSheaf.val

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- The intrinsic sheaf tensor product is isomorphic, as a sheaf of O_X-modules,
to the actual Hom coefficient sheaf of the holomorphic tangent sequence. -/
def cotangentTensorIso (hinv : k.InverseHolomorphic) :
    k.cotangentTensorSheaf ≅ k.coefficientModuleSheaf :=
  TensorSheafification.tensorIsoOfCover U (OX).property
    k.pulledCotangentModuleSheaf.val k.verticalModuleSheaf.val k.coefficientModuleSheaf
    k.tensorContraction (fun i _ h => ((k.pulledFrame hinv i).restrict h).bijective_contraction)

/-- The additive sheaf in the holomorphic tangent sequence is recovered by
forgetting the pointwise scalar action in this isomorphism. -/
def cotangentTensorAdditiveIso (hinv : k.InverseHolomorphic) :
    (SheafOfModules.toSheaf OX).obj k.cotangentTensorSheaf ≅
      k.holomorphicSequence.coefficient.sheaf :=
  (SheafOfModules.toSheaf OX).mapIso (k.cotangentTensorIso hinv)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
