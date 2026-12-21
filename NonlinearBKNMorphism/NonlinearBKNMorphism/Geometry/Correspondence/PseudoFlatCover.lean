import NonlinearBKNMorphism.Geometry.Correspondence.ChartBrackets
import NonlinearBKNMorphism.Geometry.Correspondence.RotatedBrackets

/-!
# From holomorphic Higgs data to the three pseudo-curvature equations

There is no restriction on the (1,1) curvature of the chosen horizontal
distribution. It suffices that it induces the complex structure of the
given atlas. Commutativity and holomorphicity are tested on the actual
contractions of the field.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

variable {B V : Type u} {F : Type*} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {H : RealConnection B V P.f} {θ : AlmostHiggsField P}
  {r : S} {x : X}

namespace PseudoFlat
open ComplexCoordinates

local instance baseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance fiberRank : FiniteDimensional ℝ F := Module.Finite.trans (R := ℝ) ℂ F
local instance baseReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S
local instance fiberComplete : CompleteSpace F := FiniteDimensional.completeSpace ℝ F

set_option maxHeartbeats 1000000

theorem lift_rotates (hx : P.f x ∈ (chartAt B r).source) (a : B) :
    horizontalAxis H r (Complex.I • a) x =
      (inducedJ P H).J x (horizontalAxis H r a x) := by
  let e := chartAt B r
  have hm := e.map_source hx
  have hc : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) e.symm (e (P.f x)) :=
    (mdifferentiable_chart (I := 𝓘(ℂ,B)) r).symm.mdifferentiableAt hm
  have hr : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) e.symm (e (P.f x)) :=
    (mdifferentiable_chart (I := 𝓘(ℝ,B)) r).symm.mdifferentiableAt hm
  exact (congrArg (H.lift x) (Subfibrations.complexJ_mfderiv hc hr a)).trans
    (splitJ_lift P H x (baseAxis r a (P.f x))).symm

omit [FiniteDimensional ℂ F] in
theorem axes_rotate (c : Chart (inducedJ P H).endomorphism F) (hx : x ∈ c.e.source)
    (hr : P.f x ∈ (chartAt B r).source) (a : B) :
    c.field (horizontalAxis H r (Complex.I • a)) =ᶠ[𝓝 (c.e x)]
      fun t => Complex.I • c.field (horizontalAxis H r a) t := by
  have hy := c.e.map_source hx
  have hm : P.f (c.e.symm (c.e x)) ∈ (chartAt B r).source := by rwa [c.e.left_inv hx]
  have ht := (P.smooth.continuous.continuousAt.comp (c.e.continuousAt_symm hy))
  filter_upwards [c.e.open_target.mem_nhds hy,
    ht.preimage_mem_nhds ((chartAt B r).open_source.mem_nhds hm)] with t h h'
  unfold Chart.field
  rw [lift_rotates (H := H) (P := P) (x := c.e.symm t) (r := r) h']
  exact c.cr _ (c.e.map_target h) _

theorem of_cover (C : Cover (inducedJ P H).endomorphism F) (hC : C.Smooth)
    (hθ : (realHiggs P θ).Integrable C) : PseudoFlat H θ := by
  have loc (s : S) (y : X) (hy : P.f y ∈ (chartAt B s).source) :
      ∀ a b : B, curvatureAxis H s a b y - curvatureAxis H s (Complex.I • a) (Complex.I • b) y +
        (inducedJ P H).J y (curvatureAxis H s (Complex.I • a) b y +
          curvatureAxis H s a (Complex.I • b) y) = 0 := by
    let c := C.atPoint y
    have ht : y ∈ c.e.source := C.mem y
    have d (a : B) : DifferentiableAt ℝ (c.field (horizontalAxis H s a)) (c.e y) :=
      c.field_diff (hC y) ht (horizontal_smooth (K := H) hy a)
    intro a b
    apply (c.left ht).injective
    erw [map_add (realD (B × V) F c.e y),map_sub (realD (B × V) F c.e y),
      map_zero (realD (B × V) F c.e y)]
    erw [c.cr _ ht,map_add]
    unfold curvatureAxis
    erw [c.bracket (hC y) ht (d a) (d b),c.bracket (hC y) ht (d (Complex.I • a)) (d (Complex.I • b)),
      c.bracket (hC y) ht (d (Complex.I • a)) (d b),c.bracket (hC y) ht (d a) (d (Complex.I • b))]
    exact rotating (d a) (d b) (axes_rotate c ht hy a) (axes_rotate c ht hy b)
  refine ⟨loc,?_,?_⟩
  · intro s y hy a b
    let c := C.atPoint y
    have ht : y ∈ c.e.source := C.mem y
    have h : P.f (c.e.symm (c.e y)) ∈ (chartAt B s).source := by rwa [c.e.left_inv ht]
    have d (a : B) : DifferentiableAt ℝ (c.field (horizontalAxis H s a)) (c.e y) :=
      c.field_diff (hC y) ht (horizontal_smooth (K := H) hy a)
    have g : DifferentiableAt ℂ (c.field (higgsAxis θ s b)) (c.e y) :=
      hθ.hol y s _ (c.e.map_source ht) h b
    apply (c.left ht).injective
    erw [map_add (realD (B × V) F c.e y),map_zero (realD (B × V) F c.e y)]
    erw [c.cr _ ht,c.bracket (hC y) ht (d a) (g.restrictScalars ℝ),
      c.bracket (hC y) ht (d (Complex.I • a)) (g.restrictScalars ℝ)]
    exact mixed_model (d a) g (axes_rotate c ht hy a)
  · intro s y hy a b
    let c := C.atPoint y
    have ht : y ∈ c.e.source := C.mem y
    have h : P.f (c.e.symm (c.e y)) ∈ (chartAt B s).source := by rwa [c.e.left_inv ht]
    have d (a : B) : DifferentiableAt ℂ (c.field (higgsAxis θ s a)) (c.e y) :=
      hθ.hol y s _ (c.e.map_source ht) h a
    apply (c.left ht).injective
    erw [map_zero (realD (B × V) F c.e y)]
    exact (c.bracket (hC y) ht ((d a).restrictScalars ℝ) ((d b).restrictScalars ℝ)).trans
      (commutes (d a) (d b) (hθ.commute y s _ (c.e.map_source ht) h a b))

end PseudoFlat
end NonlinearBKNMorphism.Graphs.Hamiltonian
