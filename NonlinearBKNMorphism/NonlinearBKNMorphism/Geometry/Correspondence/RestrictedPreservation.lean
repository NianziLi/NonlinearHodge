import NonlinearBKNMorphism.Geometry.Correspondence.PseudocurvatureOperators

/-!
# The restricted comoment in Remark 4.14

The first clause of the derivative condition is exactly preservation when
the real representatives exhaust the comoment domain. Uniqueness of the
conjugate is a statement about whole sections of the fibers.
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

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance restrictedBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance restrictedBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance restrictedBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


namespace AdaptedCoordinates.RealFormData

variable (d : RealFormData P θ)

theorem stable_iff_preserves
    (domain : ∀ s W, W ∈ m.space s ↔ d.RealAlong s W) :
    StableDomain (P := P) H m ↔ d.Preserves H := by
  refine ⟨d.preserves_of_stable domain, ?_⟩
  intro h s a W hW x hx
  exact (domain _ _).mpr (h s a W
    (fun y hy => ⟨(hW y hy).1,(domain _ _).mp (hW y hy).2⟩) x hx)

theorem restricted_involution
    (domain : ∀ s W, W ∈ m.space s ↔ d.RealAlong s W)
    (h : StableDomain (P := P) H m) (s : S) (a b : B) (Z : FiberSections P s) :
    d.Conjugate s (d.doubleSection H s b a) Z ↔ Z = d.primeSection H s a b := by
  have e := d.pseudocurvature_conjugate ((d.stable_iff_preserves domain).mp h) s a b
  exact ⟨fun hZ => d.conjugate_unique_image hZ e, fun hZ => hZ.symm ▸ e⟩

theorem restricted_prime_zero [PreconnectedSpace Y]
    (domain : ∀ s W, W ∈ m.space s ↔ d.RealAlong s W)
    (h : StableDomain (P := P) H m)
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (hg : PseudoFlat H θ) (s : S) (a b : B) (y : {x : X // P.f x = s}) :
    primeOperator H d.conjugate s a b y.val = 0 :=
  d.prime_zero_of_pseudoFlat ha hd ((d.stable_iff_preserves domain).mp h) hg s a b y

end AdaptedCoordinates.RealFormData
end NonlinearBKNMorphism.Graphs.Hamiltonian
