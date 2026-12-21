import NonlinearBKNMorphism.Geometry.Coupling.ProperLocal
import NonlinearBKNMorphism.Geometry.Coupling.SingleFiberBracket
import NonlinearBKNMorphism.Geometry.Coupling.RealComomentInvariant

/-!
# Fiberwise and local laws for the proper comoment

The equivariance identity applies to every pair of Hamiltonian fields
on a single fiber. Local smooth dependence and parallelism apply on the
germs of families over the base. Normalization is independent of all
choices of smooth real fiber parametrizations.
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

local instance fiberLawBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance fiberLawRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance fiberLawModelMeasure : MeasurableSpace V := borel V
local instance fiberLawFiberMeasure : MeasurableSpace Y := borel Y
local instance fiberLawModelBorel : BorelSpace V := ⟨rfl⟩
local instance fiberLawFiberBorel : BorelSpace Y := ⟨rfl⟩

local notation "E" => B × V


namespace FiberComoment

variable {f : X → S}

/-- Fiberwise linear evaluation without extending a field off its fiber. -/
def onFiber (M : FiberComoment B V f) (s : S) :
    M.space s →ₗ[ℝ] ({x : X // f x = s} → ℝ) :=
  LinearMap.pi fun x => x.property ▸ M.μ x.val

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X] [T2Space S] [SecondCountableTopology S]
    [IsManifold 𝓘(ℂ,B) 1 S] in
theorem onFiber_along (M : FiberComoment B V f)
    (A : (x : X) → TangentSpace 𝓘(ℝ,E) x) {s : S}
    (h : along f A s ∈ M.space s) (x : {x : X // f x = s}) :
    M.onFiber s ⟨_,h⟩ x = M.value A x.val := by
  obtain ⟨x,hx⟩ := x
  subst s
  exact (M.value_eq A h).symm

end FiberComoment

open FiberComoment

/-- The real trivializations used to impose normalization can be
replaced by any other compatible parametrizations, independently over
the different base points. -/
theorem fiberNormalized_iff (hp : IsProperMap P.f)
    (F : ∀ s, SymplecticSlice V Y P.f s (connectionTwo g H))
    (M : FiberComoment B V P.f) :
    FiberNormalized P g H M ↔ SymplecticSlice.Normalized F M := by
  cases isEmpty_or_nonempty S with
  | inl h =>
    constructor
    · exact fun _ => ⟨funext fun s => isEmptyElim s,fun s => isEmptyElim s⟩
    · exact fun _ => ⟨funext fun s => isEmptyElim s,fun s => isEmptyElim s⟩
  | inr h =>
    have : CompactSpace Y := RealFiber.compact P hp (Classical.choice h)
    exact SymplecticSlice.normalized_iff (RealFiber.slice P g H) F M

variable [ConnectedSpace Y]

include P in
theorem normalized_on_fiber (hp : IsProperMap P.f) {M : FiberComoment B V P.f}
    (hn : FiberNormalized P g H M) (s : S) (ξ : {x : X // P.f x = s} → E)
    (hξ : ξ ∈ M.space s) (hξ' : ξ ∈ (RealFiber.slice P g H s).hamiltonians) (y : Y) :
    let _ : CompactSpace Y := RealFiber.compact P hp s
    let F := RealFiber.slice P g H s
    M.onFiber s ⟨ξ,hξ⟩ (F.e y) = F.moment ⟨ξ,hξ'⟩ y := by
  classical
  let F := RealFiber.slice P g H s
  have : CompactSpace Y := RealFiber.compact P hp s
  let A : (x : X) → TangentSpace 𝓘(ℝ,E) x := fun x =>
    if hx : P.f x = s then ξ ⟨x,hx⟩ else 0
  have he : along P.f A s = ξ := by
    ext x : 1
    simp [along,A,x.property]
  have ha : along P.f A s ∈ M.space s := he.symm ▸ hξ
  have hv := hn.2 s A ha
  rw [he] at hv
  have := F.finite
  have := F.measure_ne
  have hm := hv.unique (F.moment_normalized ⟨ξ,hξ'⟩)
  have eq : (⟨ξ,hξ⟩ : M.space s) = ⟨_,ha⟩ := Subtype.ext he.symm
  change M.onFiber s ⟨ξ,hξ⟩ (F.e y) = _
  rw [eq,M.onFiber_along]
  exact congrFun hm y

/-- On a single fiber the bracket is taken on the real model of that
fiber. Both input fields need only admit a smooth Hamiltonian there. -/
def EquivariantOnFibers (M : FiberComoment B V P.f) : Prop :=
  ∀ (s : S) (T U : (y : Y) → TangentSpace 𝓘(ℝ,V) y),
    let F := RealFiber.slice P g H s
    F.Hamiltonian T → F.Hamiltonian U →
    F.push T ∈ M.space s ∧ F.push U ∈ M.space s ∧
    ∃ h : F.push (mlieBracket 𝓘(ℝ,V) T U) ∈ M.space s,
      ∀ y, M.onFiber s ⟨_,h⟩ (F.e y) = val F.omega y ![T y,U y]

theorem equivariant_on_fibers (hp : IsProperMap P.f) (pres : PreservesFiberForm g H)
    {M : FiberComoment B V P.f} (hn : FiberNormalized P g H M) :
    EquivariantOnFibers P g H M := by
  intro s T U F hT hU
  have : CompactSpace Y := RealFiber.compact P hp s
  have hs : Subfibrations.SmoothTwo (connectionTwo g H) := connectionTwo_smooth g H
  have hc : Graphs.MixedClosed E B P.f (connectionTwo g H) :=
    pres.mixed_closed (connectionTwo_induces g H) hs
  have hf : Subfibrations.SmoothTwo F.omega :=
    Subfibrations.SmoothTwo.pull (u := F.incl) F.smooth hs
  have hcl : Subfibrations.ClosedTwo F.omega :=
    hc.closed_fiber P.smooth hs (j := F.incl) F.smooth F.projects
  obtain ⟨hb,he⟩ := F.equivariant P.smooth hf hcl hT hU
  have hmem {ξ} (h : ξ ∈ F.hamiltonians) : ξ ∈ M.space s := by
    rw [hn.1]
    exact h
  refine ⟨hmem (F.push_mem P.smooth hT),hmem (F.push_mem P.smooth hU),hmem hb,?_⟩
  intro y
  exact (normalized_on_fiber P g H hp hn s _ (hmem hb) hb y).trans (he y)

theorem existsUnique_fiber_comoment (hp : IsProperMap P.f) (pres : PreservesFiberForm g H) :
    ∃! M : FiberComoment B V P.f,
      FiberNormalized P g H M ∧ LocalComomentLaws P g H M ∧ EquivariantOnFibers P g H M := by
  obtain ⟨M,⟨hn,hl⟩,hu⟩ := existsUnique_local_comoment P g H hp pres
  exact ⟨M,⟨hn,hl,equivariant_on_fibers P g H hp pres hn⟩,fun N hN => hu N ⟨hN.1,hN.2.1⟩⟩

end NonlinearBKNMorphism.Coupling.Global
