import ComplexFiberBundle.Cohomology.TensorProducts.BaseTensorContraction
import ComplexFiberBundle.Cohomology.Sheaves.HolomorphicModuleSheaf
import ComplexFiberBundle.Cohomology.TensorProducts.TensorSheafification
import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedBaseCurvature

/-! # The base obstruction in the tensor product of holomorphic module sheaves -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
open CategoryTheory TopologicalSpace Opposite
open scoped Manifold TensorProduct

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault HolomorphicFrames BaseTangentFrame BaseTangentFrame.HolomorphicOnBase

universe u
variable {X S E B V ι κ : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} {k : Atlas (E := E) (B := B) f U V}
  {T : OpenCover S κ}
  (A : Frames (X := TopCat.of S) T (fun s => TangentSpace 𝓘(ℂ,B) s) B)

local notation "𝒪" => scalarRingSheaf B (TopCat.of S)
local notation "df" => TangentSequence.projection (E := E) (B := B) f

def cotangentModuleSheaf : SheafOfModules 𝒪 :=
  regularModuleSheaf B (𝟙 (TopCat.of S)) (regularSections (E := B) (dualFrames A))
    (fun _ a s => regular_smul_pull (𝟙 (TopCat.of S)) (dualFrames A) mdifferentiable_id a
      (s := s.val) s.property)

variable (k) in
def directVerticalModuleSheaf : SheafOfModules 𝒪 :=
  regularModuleSheaf B (frameBaseMap k) k.verticalFields
    (fun _ a s => regular_smul_pull (frameBaseMap k) k.totalFrame k.holomorphic a
      (s := fun x => (s.val x).val) s.property)

variable (k) in
def directHomModuleSheaf : SheafOfModules 𝒪 :=
  regularModuleSheaf B (frameBaseMap k) k.holomorphicSequence.coefficient
    (fun _ a s => regular_smul_pull (frameBaseMap k) (homFrames k.baseFrame k.totalFrame)
      k.holomorphic a (s := fun x => TangentSheaves.inclusionAt df x.val (s.val x)) s.property)

namespace TangentFrameCover
variable {A} {J : Type u} (D : TangentFrameCover A k J)
local notation "K" => directHomModuleSheaf k

private def moduleHom {R' : Type u} [Ring R'] (P Q : ModuleCat.{u} R')
    (g : P →ₗ[R'] Q) : P ⟶ Q := ModuleCat.ofHom g

/-- The intrinsic contraction commutes with restriction on all base opens. -/
def contractionMorphism :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (cotangentModuleSheaf A).val (directVerticalModuleSheaf k).val ⟶ (directHomModuleSheaf k).val where
  app O := moduleHom _ _ (D.contraction O.unop)
  naturality := by
    intro O P j
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro q v
    rfl

/-- Projection formula for the actual tensor product of sheaves of 𝒪_S-modules. -/
def sheafProjectionFormula :
    TensorSheafification.tensorSheaf (scalarRingSheaf B (TopCat.of S)).property (cotangentModuleSheaf A).val (directVerticalModuleSheaf k).val ≅ K :=
  TensorSheafification.tensorIsoOfCover D.cover (scalarRingSheaf B (TopCat.of S)).property (cotangentModuleSheaf A).val (directVerticalModuleSheaf k).val K D.contractionMorphism
    (fun i O h => D.contraction_bijective_of_frame O ((D.regular i).restrict h))

/-- The underlying additive sheaves, in the category used to define H¹. -/
def additiveProjectionFormula :
    (SheafOfModules.toSheaf 𝒪).obj (TensorSheafification.tensorSheaf (scalarRingSheaf B (TopCat.of S)).property (cotangentModuleSheaf A).val (directVerticalModuleSheaf k).val) ≅
      (BaseObstruction.directImage (frameBaseMap k)).obj k.holomorphicSequence.coefficient.sheaf :=
  (SheafOfModules.toSheaf 𝒪).mapIso D.sheafProjectionFormula

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} S) :=
  SheafComparison.standardHasExt S

def tensorH1 :
    Sheaf.H.{u+1} ((BaseObstruction.directImage (frameBaseMap k)).obj k.holomorphicSequence.coefficient.sheaf) 1 ≃+
    Sheaf.H.{u+1} ((SheafOfModules.toSheaf 𝒪).obj
      (TensorSheafification.tensorSheaf (scalarRingSheaf B (TopCat.of S)).property (cotangentModuleSheaf A).val (directVerticalModuleSheaf k).val)) 1 :=
  ((Abelian.extFunctorObj (SheafComparison.IntegerSheaf.{u,u} S) 1).mapIso
    D.additiveProjectionFormula.symm).addCommGroupIsoToAddEquiv

variable {I : Type u} (L : BaseObstruction.SaturatedSplittings (frameBaseMap k) k.holomorphicSequence I)
    (comp : ∀ (O : Opens X) (a : k.holomorphicSequence.ambient.sections O)
      (c : k.holomorphicSequence.base.sections O),
      k.holomorphicSequence.ambient.pred (fun x => (a.val x).comp (c.val x)))

/-- The obstruction δ_S(id) in H¹(S, Ω¹_S ⊗_{𝒪_S} f_* T_{X/S}). -/
def tensorObstruction : Sheaf.H.{u+1} ((SheafOfModules.toSheaf 𝒪).obj
    (TensorSheafification.tensorSheaf (scalarRingSheaf B (TopCat.of S)).property (cotangentModuleSheaf A).val (directVerticalModuleSheaf k).val)) 1 :=
  D.tensorH1 (BaseObstruction.obstruction (frameBaseMap k) k.holomorphicSequence L comp)

theorem tensorObstruction_zero_iff :
    D.tensorObstruction L comp = 0 ↔ k.holomorphicSequence.HasGlobalSplitting := by
  unfold tensorObstruction
  rw [← D.tensorH1.map_zero, D.tensorH1.injective.eq_iff]
  exact BaseObstruction.obstruction_zero_iff (frameBaseMap k) k.holomorphicSequence L comp

section Curvature

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  (C : AdaptedFrames.Calculus k) (h : C.ImageAnalysis) (nabla : C.PureConnection)

/-- In the sheafified base tensor coefficients the splitting obstruction equals
the cohomology class obtained from the connection curvature. -/
theorem tensorObstruction_eq_curvature :
    D.tensorObstruction L k.regularPrecomposition.precomp =
      D.tensorH1 (C.directImageCurvatureClass L h nabla) := by
  apply congrArg D.tensorH1
  apply BaseObstruction.obstruction_eq_curvatureClass

end Curvature

end TangentFrameCover
end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
