import NonlinearBKNMorphism.Geometry.Correspondence.RealizedAtlas
import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsMorphisms

/-!
# Transport of a projected complex structure and a vertical tensor

The projection from the realized complex manifold is holomorphic.
The transported tensor is complex linear and takes values in the
kernel of this projection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Realized

open ComplexCoordinates NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

universe u
local instance realModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance realTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {S : ComplexManifold.{u}} {V X Y E : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (S.model × V) X] [IsManifold 𝓘(ℝ, S.model × V) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {P : ComplexFiberBundleOver S.model V X S.carrier Y} {I : TotalJ P}
    (C : Cover I.endomorphism E) (T : HiggsTensor P)

local notation "B" => S.model
local notation "A" => S.model × V
local notation "IB" => 𝓘(ℂ,S.model)
local notation "IC" => 𝓘(ℂ,C.realized.model)

def proj : ComplexManifold.HolomorphicMap C.realized S where
  toFun := P.f
  holomorphic := C.holomorphic_base (f := P.f) (P.smooth.mdifferentiable (by simp)) I.base

theorem proj_d (x : X) (v : A) :
    (mfderiv IC IB (proj C) (C.identify x)
      (realD A C.realized.model C.identify x v) : B) = realD A B P.f x v := by
  have h := Cover.restrict_derivative ((proj C).holomorphic (C.identify x))
  rw [h.2]
  exact DFunLike.congr_fun (realD_comp x h.1 (C.identify_mdifferentiable x)).symm v

theorem submersive (H : Horizontal P) (x : C.realized.carrier) :
    Function.Surjective (mfderiv IC IB (proj C) x) := by
  obtain ⟨z,rfl⟩ := C.identify.surjective x
  intro v
  exact ⟨_, (proj_d C z (H.lift z v)).trans (H.base z v)⟩

def push (x : X) : B →ₗ[ℝ] C.realized.model where
  toFun b := realD A C.realized.model C.identify x (T.theta x b).val
  map_add' b d := by rw [map_add,Submodule.coe_add]; exact map_add _ _ _
  map_smul' r b := by rw [map_smul,Submodule.coe_smul]; exact map_smul _ _ _

theorem push_I (x : X) (b : B) : push C T x (Complex.I • b) = Complex.I • push C T x b := by
  change realD A C.realized.model C.identify x (T.theta x _).val = _
  rw [T.linear_I,← I.vertical]
  exact C.identify_complex x _

def tensor (x : C.realized.carrier) : B →L[ℂ] C.realized.model :=
  let z := C.identify.symm x
  let L : B →ₗ[ℂ] C.realized.model :=
    { toFun := push C T z
      map_add' := map_add _
      map_smul' := fun a b => by
        change push C T z (a • b) = a • push C T z b
        rw [complex_smul_split a b,complex_smul_split a (push C T z b),
          map_add,map_smul,map_smul,push_I] }
  L.toContinuousLinearMap

theorem tensor_eq (x : X) (b : B) :
    tensor C T (C.identify x) b = realD A C.realized.model C.identify x (T.theta x b).val := rfl

theorem vertical (x : C.realized.carrier) (b : B) :
    mfderiv IC IB (proj C) x (tensor C T x b) = 0 := by
  obtain ⟨z,rfl⟩ := C.identify.surjective x
  exact (proj_d C z (T.theta z b).val).trans (T.theta z b).property

end NonlinearBKNMorphism.Graphs.Realized
