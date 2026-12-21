import NonlinearBKNMorphism.Geometry.Correspondence.AdaptedCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalHamiltonian

/-!
# Fiber laws in relative dimension zero

The adapted differential identifies the vertical tangent with zero.
Consequently every comoment vanishes, and the Hamiltonian law,
parallelism and preservation of the fiber form are automatic.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

namespace DiscreteFiber

open GeometricData Filter

variable [Subsingleton F]

variable {W : X → Opens (B × F)} {J : X → Type j}
    (q : (x : X) → AdaptedCoordinates (P := P) H x (W x) (J x))

local instance : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S
local notation "IX" => 𝓘(ℝ,B × V)

include q

theorem ker_zero (x : X) (v : B × V) (h : D (B × V) B P.f x v = 0) : v = 0 := by
  apply (q x).coordinates.injective
  exact Prod.ext (((q x).projection v).trans
    (h.trans (congrArg Prod.fst (map_zero (q x).coordinates)).symm)) (Subsingleton.elim _ _)

theorem vertical_zero (x : X) (v : verticalSpace B V P.f x) : v = 0 :=
  Subtype.ext (ker_zero q x v.val v.property)

theorem model_zero (c : RelativeChart P) (y : B × V) (hy : y ∈ c.c.target) (v : V) : v = 0 := by
  have he := ker_zero q _ _ (c.vertical y hy v)
  have h := c.direct y hy (0,v)
  rw [he,map_zero] at h
  exact congrArg Prod.snd h.symm

theorem preserves (g : FiberwiseKahlerMetric P) : PreservesFiberForm g H := by
  intro c A _ y hy r v w
  rw [model_zero q c y hy v,model_zero q c y hy w]
  simp

variable (m : FiberComoment B V P.f)

theorem domain_zero (s : S) (Z : m.space s) : Z = 0 := by
  apply Subtype.ext
  funext y
  exact ker_zero q _ _ (m.vertical s Z.val Z.property y)

theorem value_zero (Z : (y : X) → TangentSpace IX y) : m.value Z = fun _ => 0 := by
  funext y
  unfold FiberComoment.value
  split
  · rename_i h
    rw [domain_zero q m _ ⟨_,h⟩,map_zero]
  · rfl

theorem relativeLaw (g : FiberwiseKahlerMetric P) : RelativeLaw g m := by
  intro r A hA x hx
  rw [value_zero q m]
  refine ⟨contMDiffAt_const,?_⟩
  intro v
  rw [vertical_zero q x v,Submodule.coe_zero,map_zero,neg_zero]
  exact map_zero _

theorem admissible_zero {r : S} {Y : (y : X) → TangentSpace IX y}
    (h : m.Admissible Y r) (x : X) (hx : P.f x ∈ (chartAt B r).source) : Y =ᶠ[𝓝 x] 0 := by
  filter_upwards [(P.smooth x).continuousAt.eventually
    ((chartAt B r).open_source.eventually_mem hx)] with y hy
  exact ker_zero q _ _ (m.vertical _ _ (h y hy).2 ⟨y,rfl⟩)

theorem parallel : m.Parallel H := by
  intro r a Y hY x hx
  let Z := horizontalAxis H r a
  let R := mlieBracket IX Z Y
  have he : FiberComoment.along P.f R (P.f x) = 0 := by
    funext y
    have hy := admissible_zero q m hY y.val (y.property.symm ▸ hx)
    have e := (Filter.EventuallyEq.rfl (f := Z)).mlieBracket_vectorField_eq hy
    erw [mlieBracket_zero_right] at e
    exact e
  change FiberComoment.along P.f R (P.f x) ∈ m.space (P.f x) ∧
    D (B × V) ℝ (m.value Y) x (Z x) = m.value R x
  rw [he,value_zero q m,value_zero q m]
  exact ⟨(m.space _).zero_mem,by simp [D]; rfl⟩

end DiscreteFiber

end NonlinearBKNMorphism.Graphs.Hamiltonian
