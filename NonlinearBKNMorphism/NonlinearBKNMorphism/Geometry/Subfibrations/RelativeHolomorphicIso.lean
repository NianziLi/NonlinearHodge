import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicFrameIso
import NonlinearBKNMorphism.Geometry.Subfibrations.VerticalHolFrames

/-!
# Holomorphicity of an invertible relative differential

The isomorphism is induced by the given differential. It acts on the
vertical tangent bundle and the pullback bundle, even where the map
of total spaces is singular.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.VerticalAtlas

open Graphs Graphs.ComplexCoordinates Sections
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.DolbeaultOperators

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {d : QuotientDbar P}
  (C : BaseCover (dolbeaultJ P d)) (hC : C.toCover.Smooth)

set_option maxHeartbeats 800000

universe a b c

variable {L : Type u} {Z : Type a} {M : Type b} {N : Type c}
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (L × V) Z] [IsManifold 𝓘(ℝ, L × V) ∞ Z]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace L M] [IsManifold 𝓘(ℂ, L) 1 M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ∞ N]
  {Q : ComplexFiberBundleOver L V Z M N} {d' : QuotientDbar Q}
  (T : BaseCover (dolbeaultJ Q d')) (hT : T.toCover.Smooth)
  (f : X → Z) (e : ∀ x, P.T10 x ≃ₗ[ℂ] Q.T10 (f x))

/-- One pair of complex atlases for both holomorphic submersions,
the map of total spaces, and the isomorphism of relative tangent bundles. -/
def RelativeIso : Prop :=
  let π := P.f
  let ρ := Q.f
  let U := frames C hC
  let W := frames T hT
  letI := C.toCover.charts
  letI := T.toCover.charts
  IsManifold 𝓘(ℂ,B × V) ∞ X ∧ IsManifold 𝓘(ℂ,L × V) ∞ Z ∧
    MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) π ∧
    MDifferentiable 𝓘(ℂ,L × V) 𝓘(ℂ,L) ρ ∧
    ∃ hf : ContMDiff 𝓘(ℂ,B × V) 𝓘(ℂ,L × V) ∞ f,
      U.HolomorphicPullback W ⟨f,hf⟩ e

theorem relative_iso
    (hf : MDifferentiable 𝓘(ℝ,B × V) 𝓘(ℝ,L × V) f)
    (h : ∀ x v, realD (B × V) (L × V) f x ((dolbeaultJ P d).endomorphism x v) =
      (dolbeaultJ Q d').endomorphism (f x) (realD (B × V) (L × V) f x v))
    (he : ∀ x (a : P.T10 x), vr (e x a).val = realD (B × V) (L × V) f x (vr a.val)) :
    RelativeIso C hC T hT f e := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hs := smooth hf h C.toCover T.toCover
  refine ⟨manifold C.toCover, manifold T.toCover,
    C.toCover.holomorphic_base (P.smooth.mdifferentiable (by simp)) (dolbeaultJ P d).base,
    T.toCover.holomorphic_base (Q.smooth.mdifferentiable (by simp)) (dolbeaultJ Q d').base,
    hs,?_⟩
  refine @ComplexFrames.holomorphic_of_reads (B × V) X (L × V) Z V
    _ _ _ C.toCover.charts _ _ _ T.toCover.charts _ _ _ _ _ _ _ _
    (frames C hC) (frames T hT) ⟨f,hs⟩ e _ ?_
  intro i
  refine ⟨block (C.atPoint i) (T.atPoint (f i)) f,?_,?_⟩
  · exact smooth_block hf h C.toCover i (T.atPoint (f i)) (C.mem i) (T.mem _)
  · intro x hx hz a
    refine read_block hf h (C.atPoint i) (T.atPoint (f i)) hx hz (read_frame C hC i hx a) ?_
    rw [← he x a]
    exact read_frame T hT (f i) hz (e x a)

end NonlinearBKNMorphism.Subfibrations.VerticalAtlas

