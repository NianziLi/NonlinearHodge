import NonlinearBKNMorphism.Geometry.Coupling.CanonicalComoment
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalHamiltonian

/-!
# The comoment of a symplectic connection

Preservation of the fiber form gives the required mixed closedness
of the canonical vertical extension. This construction precedes the
choice of a horizontal curvature correction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Sections Subfibrations MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

open NzLean.ComplexGeometry.Definition21
universe u v w z r

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [T2Space S] [SecondCountableTopology S]
    [TopologicalSpace Z] [ChartedSpace V Z] [T2Space Z] [IsManifold 𝓘(ℝ,V) ∞ Z]
    [SecondCountableTopology Z]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y] [CompactSpace Y]
    (P : ComplexFiberBundleOver B V X S Z)

local instance preservingMomentBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance preservingMomentRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    (H : RealConnection B V P.f)

open Graphs.Hamiltonian VectorField
open NzLean.RelativelyKahlerFibrations.Definition42

variable (g : FiberwiseKahlerMetric P)
    (F : ∀ s, SymplecticSlice V Y P.f s (connectionTwo g H))

local notation "E" => B × V

/-- The comoment is uniquely fixed by the fiberwise differential and the
zero mean. The connection is only assumed to preserve the relative form. -/
theorem existsUnique_symplectic_comoment_real (hp : PreservesFiberForm g H) :
    ∃! M : FiberComoment B V P.f,
      SymplecticSlice.Normalized F M ∧ RelativeLaw g M ∧ M.Parallel H ∧
      ∀ (r : S) (T ξ : (x : X) → TangentSpace 𝓘(ℝ,E) x),
        M.Admissible T r → M.Admissible ξ r → ∀ x, P.f x ∈ (chartAt B r).source →
        FiberComoment.along P.f (mlieBracket 𝓘(ℝ,E) T ξ) (P.f x) ∈ M.space (P.f x) ∧
          M.value (mlieBracket 𝓘(ℝ,E) T ξ) x = val (connectionTwo g H) x ![T x,ξ x] := by
  have ind := connectionTwo_induces g H
  have hw : Subfibrations.SmoothTwo (connectionTwo g H) := connectionTwo_smooth g H
  have hc : Graphs.MixedClosed E B P.f (connectionTwo g H) := hp.mixed_closed ind hw
  simp_rw [relativeLaw_iff ind]
  exact existsUnique_parallel_comoment_real P F H hw hc
    (fun x b v hv => ind.orthogonal x b ⟨v,hv⟩)

end NonlinearBKNMorphism.Coupling.Global

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Sections Subfibrations MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

open NzLean.ComplexGeometry.Definition21
universe u v w z r

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [T2Space S] [SecondCountableTopology S]
    [TopologicalSpace Z] [ChartedSpace V Z] [T2Space Z] [IsManifold 𝓘(ℝ,V) ∞ Z]
    [SecondCountableTopology Z]
    [TopologicalSpace Y] [ChartedSpace V Y] [CompactSpace Y] [IsManifold 𝓘(ℂ,V) 1 Y]
    (P : ComplexFiberBundleOver B V X S Z)

local instance complexpreservingMomentBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance complexpreservingMomentRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    (H : RealConnection B V P.f)

open Graphs.Hamiltonian VectorField
open NzLean.RelativelyKahlerFibrations.Definition42

variable (g : FiberwiseKahlerMetric P)
    (F : ∀ s, FiberSlice V Y P.f s (connectionTwo g H))

local notation "E" => B × V

/-- The comoment is uniquely fixed by the fiberwise differential and the
zero mean. The connection is only assumed to preserve the relative form. -/
theorem existsUnique_symplectic_comoment (hp : PreservesFiberForm g H) :
    ∃! M : FiberComoment B V P.f,
      FiberSlice.Normalized F M ∧ RelativeLaw g M ∧ M.Parallel H ∧
      ∀ (r : S) (T ξ : (x : X) → TangentSpace 𝓘(ℝ,E) x),
        M.Admissible T r → M.Admissible ξ r → ∀ x, P.f x ∈ (chartAt B r).source →
        FiberComoment.along P.f (mlieBracket 𝓘(ℝ,E) T ξ) (P.f x) ∈ M.space (P.f x) ∧
          M.value (mlieBracket 𝓘(ℝ,E) T ξ) x = val (connectionTwo g H) x ![T x,ξ x] := by
  simp_rw [FiberSlice.normalized_iff_real F]
  exact existsUnique_symplectic_comoment_real P H g (fun s => (F s).toSymplecticSlice) hp

end NonlinearBKNMorphism.Coupling.Global
