import NonlinearBKNMorphism.Geometry.Coupling.UniqueMoment
import NonlinearBKNMorphism.Geometry.Coupling.EquivariantMoment
import NonlinearBKNMorphism.Geometry.Coupling.ParallelMoment

/-!
# The normalized comoment of a bundle

Each fiber may be parameterized independently. The domain is the full
space of vertical fields whose contractions admit a primitive on the
fiber. No choice of primitives smooth in the base is required.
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
    (P : ComplexFiberBundleOver B V X S Z) {W : Subfibrations.TwoForm (B × V) X}
    (F : ∀ s, SymplecticSlice V Y P.f s W)

local instance canonicalComomentBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance canonicalComomentRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    (H : RealConnection B V P.f)
    (hw : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B P.f W)

local notation "E" => B × V

open VectorField

variable (orth : ∀ x b (v : B × V), D (B × V) B P.f x v = 0 →
  val W x ![H.lift x b,v] = 0)

include hw hc orth in
theorem existsUnique_parallel_comoment_real :
    ∃! M : FiberComoment B V P.f,
      SymplecticSlice.Normalized F M ∧ M.HamiltonianLaw W ∧ M.Parallel H ∧
      ∀ (r : S) (T ξ : (x : X) → TangentSpace 𝓘(ℝ,E) x),
        M.Admissible T r → M.Admissible ξ r → ∀ x, P.f x ∈ (chartAt B r).source →
        FiberComoment.along P.f (mlieBracket 𝓘(ℝ,E) T ξ) (P.f x) ∈ M.space (P.f x) ∧
          M.value (mlieBracket 𝓘(ℝ,E) T ξ) x = val W x ![T x,ξ x] :=
  ⟨SymplecticSlice.comoment F,
    ⟨SymplecticSlice.normalized_comoment F, bundle_moment_law P F H hw hc,
      bundle_moment_parallel P F H hw hc orth,
      fun _ _ _ ht ha _ hx => bundle_moment_equivariant P F H hw hc ht ha hx⟩,
    fun _ h => h.1.unique F⟩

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
    (P : ComplexFiberBundleOver B V X S Z) {W : Subfibrations.TwoForm (B × V) X}
    (F : ∀ s, FiberSlice V Y P.f s W)

local instance complexcanonicalComomentBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance complexcanonicalComomentRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    (H : RealConnection B V P.f)
    (hw : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B P.f W)

local notation "E" => B × V

open VectorField

variable (orth : ∀ x b (v : B × V), D (B × V) B P.f x v = 0 →
  val W x ![H.lift x b,v] = 0)

include hw hc orth in
theorem existsUnique_parallel_comoment :
    ∃! M : FiberComoment B V P.f,
      FiberSlice.Normalized F M ∧ M.HamiltonianLaw W ∧ M.Parallel H ∧
      ∀ (r : S) (T ξ : (x : X) → TangentSpace 𝓘(ℝ,E) x),
        M.Admissible T r → M.Admissible ξ r → ∀ x, P.f x ∈ (chartAt B r).source →
        FiberComoment.along P.f (mlieBracket 𝓘(ℝ,E) T ξ) (P.f x) ∈ M.space (P.f x) ∧
          M.value (mlieBracket 𝓘(ℝ,E) T ξ) x = val W x ![T x,ξ x] := by
  simp_rw [FiberSlice.normalized_iff_real F]
  exact existsUnique_parallel_comoment_real P (fun s => (F s).toSymplecticSlice) H hw hc orth

end NonlinearBKNMorphism.Coupling.Global
