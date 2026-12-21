import NonlinearBKNMorphism.Geometry.Coupling.MomentBracket
import NonlinearBKNMorphism.Geometry.Coupling.LocalTransport

/-!
# Parallelism of the normalized fiberwise comoment

The horizontal derivative is a Hamiltonian for the Lie bracket.
Its mean vanishes by differentiating the fiber integral, so it is
the unique normalized Hamiltonian of that bracket.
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

local instance parallelMomentBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance parallelMomentRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    (H : RealConnection B V P.f)
    (hw : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B P.f W)

local notation "E" => B × V
local notation "μ" => SymplecticSlice.comoment F

open VectorField

variable (orth : ∀ x b (v : B × V), D (B × V) B P.f x v = 0 →
  val W x ![H.lift x b,v] = 0)

include orth hw hc

theorem bundle_moment_parallel : (μ).Parallel H := by
  intro r a ξ ha x hx
  let T := horizontalAxis H r a
  let g := (μ).value ξ
  have ht (y : X) (hy : P.f y ∈ (chartAt B r).source) :=
    horizontal_smooth (P := P) (K := H) hy a
  have hl := bundle_moment_law P F H hw hc r ξ ha
  have hp (y : X) (hy : P.f y ∈ (chartAt B r).source) :
      D E B (chartAt B r ∘ P.f) y (T y) = a := by
    have hm : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B r) (P.f y) :=
      (mdifferentiable_chart r).mdifferentiableAt hy
    have hm' := mfderiv_comp y hm ((P.smooth y).mdifferentiableAt (by simp))
    have hr : D E B P.f y (T y) = baseAxis r a (P.f y) := H.right _ _
    refine (DFunLike.congr_fun hm' (T y)).trans ?_
    change D B B (chartAt B r) (P.f y) (D E B P.f y (T y)) = a
    rw [hr]
    exact forward_chartInverse (chartAt B r) contMDiffOn_chart contMDiffOn_chart_symm
      _ hy a
  have he (y : X) (_ : P.f y ∈ (chartAt B r).source) (v : E) (hv : D E B P.f y v = 0) :
      D E ℝ (fun _ => (0 : ℝ)) y v = -val W y ![T y,v] := by
    have hv' : val W y ![T y,v] = 0 := orth y _ _ hv
    rw [hv',neg_zero]
    unfold D
    rw [mfderiv_const]; rfl
  have hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g (P.f ⁻¹' (chartAt B r).source) :=
    fun y hy => (hl _ hy).1.contMDiffWithinAt
  have hr (y : X) (hy : P.f y = P.f x) : RelativePatch.LiftCondition P.f W y
      (baseAxis r a (P.f x)) (T y) :=
    ⟨(show D E B P.f y (T y) = baseAxis r a (P.f y) from H.right _ _).trans
      (congrArg (baseAxis r a) hy),orth y _⟩
  have hz := local_derivative_mean_zero P.smooth hw hc (bundle_symplectic_covers P F)
    (chartAt B r).open_source hx hg (baseAxis r a (P.f x)) (fun y => T y) hr
    (fun _ hy => (SymplecticSlice.admissible_normalized F ha hy).zero)
  have h := SymplecticSlice.moment_bracket P F H hw hc ha hx T a (fun _ => 0)
    ht hp (fun _ _ => contMDiffAt_const) he hz
  exact ⟨h.1,(h.2 x rfl).symm⟩

end NonlinearBKNMorphism.Coupling.Global


