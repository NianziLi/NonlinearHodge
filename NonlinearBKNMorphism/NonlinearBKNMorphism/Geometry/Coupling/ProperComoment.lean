import NonlinearBKNMorphism.Geometry.Coupling.RealFiberSlice
import NonlinearBKNMorphism.Geometry.Coupling.SymplecticComoment

/-!
# The comoment on a proper symplectic bundle

The typical fiber only carries a real smooth atlas. Properness gives
compactness, and the compatible metric on each fiber gives the measure
for normalization. The connection supplies its own vertical extension.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Graphs.Hamiltonian VectorField MeasureTheory
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance properMomentBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance properMomentRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance properMomentModelMeasure : MeasurableSpace V := borel V
local instance properMomentFiberMeasure : MeasurableSpace Y := borel Y
local instance properMomentModelBorel : BorelSpace V := ⟨rfl⟩
local instance properMomentFiberBorel : BorelSpace Y := ⟨rfl⟩

local notation "E" => B × V

/-- The domain consists of all fields on a fiber with exact negative
contraction. Each primitive has zero integral for the symplectic volume. -/
def FiberNormalized (M : FiberComoment B V P.f) : Prop :=
  SymplecticSlice.Normalized (RealFiber.slice P g H) M

/-- Equivariance together with stability of the Hamiltonian domain under
the bracket of admissible fields. -/
def FiberEquivariant (M : FiberComoment B V P.f) : Prop :=
  ∀ (r : S) (T ξ : (x : X) → TangentSpace 𝓘(ℝ,E) x),
    M.Admissible T r → M.Admissible ξ r → ∀ x, P.f x ∈ (chartAt B r).source →
    FiberComoment.along P.f (mlieBracket 𝓘(ℝ,E) T ξ) (P.f x) ∈ M.space (P.f x) ∧
      M.value (mlieBracket 𝓘(ℝ,E) T ξ) x = val (connectionTwo g H) x ![T x,ξ x]

variable [ConnectedSpace Y]

/-- Remark 4.3. No extension of the relative two-form, choice of smooth
Hamiltonians, or complex atlas on the typical fiber is an input. -/
theorem existsUnique_proper_comoment (hp : IsProperMap P.f) (pres : PreservesFiberForm g H) :
    ∃! M : FiberComoment B V P.f,
      FiberNormalized P g H M ∧ RelativeLaw g M ∧ M.Parallel H ∧ FiberEquivariant P g H M := by
  cases isEmpty_or_nonempty S with
  | inl h =>
    let M : FiberComoment B V P.f :=
      { space := fun s => isEmptyElim s
        vertical := fun s => isEmptyElim s
        μ := fun x => isEmptyElim (P.f x) }
    refine ⟨M, ⟨⟨funext fun s => isEmptyElim s,fun s => isEmptyElim s⟩,
      fun s => isEmptyElim s, fun s => isEmptyElim s, fun s => isEmptyElim s⟩,?_⟩
    exact fun N _ => FiberComoment.ext_value N M (funext fun s => isEmptyElim s)
      (fun s => isEmptyElim s)
  | inr h =>
    have : CompactSpace Y := RealFiber.compact P hp (Classical.choice h)
    exact existsUnique_symplectic_comoment_real P H g (RealFiber.slice P g H) pres

end NonlinearBKNMorphism.Coupling.Global
