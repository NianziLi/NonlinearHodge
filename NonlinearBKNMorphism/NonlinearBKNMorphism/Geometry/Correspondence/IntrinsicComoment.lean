import NonlinearBKNMorphism.Geometry.Correspondence.MomentGerm
import NonlinearBKNMorphism.Geometry.Correspondence.ChartVelocity

/-!
# Comoment forms in arbitrary base coordinates

At a point choose a local coordinate frame for the horizontal bracket
calculation. A different frame may be used for the integral. The change
of frame in the two derivative tests comes from the same Hessian.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

namespace Hamiltonian

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)

    [FiniteDimensional ℝ B]

open SmoothMorphism Transgression


open Filter
open scoped Topology


open Coupling.Global

def baseObs (e : OpenPartialHomeomorph S B) (s : S) (y : X) : B →L[ℝ] ℝ :=
  (obs c y).comp (anchor e s (P.f y))

/-- The two equations refer to a local coordinate frame normalized
at the image of x. They only concern the original bundle. -/
def LocalParallel (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph S B, P.f x ∈ e.source ∧
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e.symm e.target ∧
    ParallelGerm c x (baseObs c e (P.f x))

/-- Coefficients of the moment one-form in a base chart. -/
def inChart (f : OpenPartialHomeomorph S B) : X → B →L[ℝ] ℝ :=
  kForm c (fun z => D B B f.symm (f z))

variable {c} {x : X} {e f : OpenPartialHomeomorph S B}
    (he : P.f x ∈ e.source) (hf : P.f x ∈ f.source)
    (ce : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e e.source)
    (ci : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e.symm e.target)
    (cf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ f f.source)
    (fi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ f.symm f.target)

include he hf ce ci fi in
theorem inChart_germ :
    ∀ᶠ y in 𝓝 x, inChart c f y =
      -((baseObs c e (P.f x) y).comp (transition e f (P.f x) (P.f y)) +
        (baseObs c e (P.f x) y).comp (transition e f (P.f x) (P.f y))) := by
  have ht := transition_comp e f (P.f x) he hf ce ci fi
  filter_upwards [P.smooth.continuous.continuousAt.eventually ht] with y hy
  apply ContinuousLinearMap.ext
  intro v
  simp only [inChart, kForm, baseObs, neg_apply,
    add_apply, ContinuousLinearMap.comp_apply, ← hy]

include cf fi in
theorem inChart_regular (hp : ∀ y, LocalParallel c y) :
    ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (inChart c f) (P.f ⁻¹' f.source) := by
  intro y hy
  obtain ⟨e,he,ce,ci,h⟩ := hp y
  have hd := (transition_smooth e f (P.f y) he hy ce cf fi).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  exact (h.regularity hd (inChart_germ (x := y) he hy ce ci fi)).contMDiffWithinAt

include cf fi hf in
theorem LocalParallel.tests (hp : LocalParallel c x) (hs : SmoothConjugateField P θbar)
    (m : Hermitian.Model (fiberHermitian P g x) (firstDim P x)) (r v w : B)
    (hv : D B B f.symm (f (P.f x)) v = r)
    (hw : D B B f.symm (f (P.f x)) w = Complex.I • r) :
    ChartTests ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ))
      x r (inChart c f) (fiberHermitian P g x) m (((c x).direction r).inModel m) v w := by
  obtain ⟨e,he,ce,ci,h⟩ := hp
  have hd := (transition_smooth e f (P.f x) he hf ce cf fi).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hT := transition_point e f (P.f x) he hf ce ci fi
  have hs' := transition_symm e f (P.f x) he hf ce cf fi v w
  rw [hv, hw] at hs'
  exact h.chartTests hd (inChart_germ he hf ce ci fi) hs m r v w
    (by rw [hT, hv]) (by rw [hT, hw]) hs'

end Hamiltonian
end NonlinearBKNMorphism.Graphs
