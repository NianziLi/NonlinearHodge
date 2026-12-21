import NonlinearBKNMorphism.Geometry.Coupling.BundleMomentLaw
import NonlinearBKNMorphism.Geometry.Coupling.HamiltonianBracket

/-!
# Normalized brackets of projectable fields

Subtracting constants is unnecessary when the derivative of the
Hamiltonian already has zero mean. This covers both the derivative
along a horizontal lift and the action of a vertical Hamiltonian.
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

local instance momentBracketBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance momentBracketRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    (H : RealConnection B V P.f)
    (hw : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B P.f W)

local notation "E" => B × V
local notation "μ" => SymplecticSlice.comoment F

open VectorField Bundle

section Action

variable {A M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace M] [ChartedSpace A M] [IsManifold 𝓘(ℝ,A) ∞ M]
    {x : M} {g : M → ℝ} {T : (y : M) → TangentSpace 𝓘(ℝ,A) y}

theorem smooth_action_at (hg : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ g x)
    (hT : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,T y⟩ : TangentBundle 𝓘(ℝ,A) M)) x) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ (fun y => D A ℝ g y (T y)) x := by
  have ht := hg.contMDiffAt_tangentMap (X := ⟨x,T x⟩) (m := ∞) (by simp)
  have h := ht.comp (f := fun y => (⟨y,T y⟩ : TangentBundle 𝓘(ℝ,A) M)) x hT
  simpa only [trivializationAt_model_space_apply] using!
    (contMDiffAt_totalSpace_iff.mp h).2

end Action

namespace SymplecticSlice

variable {r : S} {ξ : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}
    (ha : (comoment F).Admissible ξ r)

include ha in
theorem admissible_vertical {x : X} (hx : P.f x ∈ (chartAt B r).source) :
    D E B P.f x (ξ x) = 0 :=
  (μ).vertical (P.f x) _ (ha x hx).2 ⟨x,rfl⟩

include ha H hw hc in
theorem moment_bracket {s : S} (hs : s ∈ (chartAt B r).source)
    (T : (y : X) → TangentSpace 𝓘(ℝ,E) y) (a : B) (h : X → ℝ)
    (ht : ∀ x, P.f x ∈ (chartAt B r).source →
      ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
        (fun y => (⟨y,T y⟩ : TangentBundle 𝓘(ℝ,E) X)) x)
    (hp : ∀ x, P.f x ∈ (chartAt B r).source → D E B (chartAt B r ∘ P.f) x (T x) = a)
    (hh : ∀ x, P.f x ∈ (chartAt B r).source → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ h x)
    (he : ∀ x, P.f x ∈ (chartAt B r).source → ∀ v : E, D E B P.f x v = 0 →
      D E ℝ h x v = -val W x ![T x,v])
    (hz : (∫ y, D E ℝ ((μ).value ξ) ((F s).incl y) (T ((F s).incl y))
      ∂(F s).measure) = 0) :
    FiberComoment.along P.f (mlieBracket 𝓘(ℝ,E) T ξ) s ∈ (μ).space s ∧
      ∀ x, P.f x = s →
        (μ).value (mlieBracket 𝓘(ℝ,E) T ξ) x = D E ℝ ((μ).value ξ) x (T x) := by
  have hl := bundle_moment_law P F H hw hc r ξ ha
  have hj (x : X) (hx : P.f x = s) :
      D E B P.f x (mlieBracket 𝓘(ℝ,E) T ξ x) = 0 ∧
      ∀ v : E, D E B P.f x v = 0 → D E ℝ (fun y => D E ℝ ((μ).value ξ) y (T y)) x v =
        -val W x ![mlieBracket 𝓘(ℝ,E) T ξ x,v] := by
    have hm : P.f x ∈ (chartAt B r).source := by rw [hx]; exact hs
    have hn := (P.smooth x).continuousAt.eventually ((chartAt B r).open_source.eventually_mem hm)
    exact hamiltonian_bracket (H := T) (Y := ξ) P.smooth hw hc hm
      (ht x hm) (ha x hm).1 (hn.mono hp) (hn.mono (fun _ hy => admissible_vertical P F ha hy))
      (hh x hm) (hl x hm).1 (hn.mono he) (hn.mono (fun y hy => (hl y hy).2))
      (extend_vertical H x)
  apply value_of_normalized F P.smooth (g := fun y => D E ℝ ((μ).value ξ) y (T y))
    _ (fun x hx => (hj x hx).1) (fun x hx => (hj x hx).2) hz
  intro x hx
  have hm : P.f x ∈ (chartAt B r).source := by rw [hx]; exact hs
  exact (smooth_action_at (T := T) (hl x hm).1 (ht x hm)).mdifferentiableAt (by simp)

end SymplecticSlice
end NonlinearBKNMorphism.Coupling.Global


