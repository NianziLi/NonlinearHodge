import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# Auxiliary factor data for the anomaly identity

On each bundle the connection form and the curvature potential give
a pointwise two-form whose horizontal correction is zero. Its only use
is to supply the coefficient data for the anomaly calculation. There is
no smoothness or closedness claim for this form, and the graph metric
and volume can be defined with the original geometric data.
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

open SmoothMorphism

/-- Extend the vertical form by the negative of the curvature potential
on lifted base directions. The potential can depend on the fiber point. -/
def auxiliaryTwo : Subfibrations.TwoForm (B × V) X :=
  fun x => show Coupling.TwoForm (B × V) from
    alternating (T := B × V) (Bochner.connectionForm g H x)
      ((Bochner.connectionForm_induces g H).alternating x) -
      Global.val (Global.total (B × V) P.f (realPotential c)) x

def auxiliaryForm (x : X) : RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ :=
  bilinear (T := B × V) (Global.val (A := B × V) (auxiliaryTwo c) x)

theorem auxiliary_eval (x : X) (a b : RealT B V x) :
    auxiliaryForm c x a b = Bochner.connectionForm g H x a b -
      bilinear (realPotential c x) (bundleD (B := B) (V := V) P.f x a)
        (bundleD (B := B) (V := V) P.f x b) := by
  exact congrArg (fun r : ℝ => Bochner.connectionForm g H x a b - r)
    (Global.eval_comp (realPotential c x) (Global.D (B × V) B P.f x) a b)

/-- Agreement with the connection form whenever one input is vertical. -/
theorem auxiliary_vertical (x : X) (a : RealT B V x) (v : verticalSpace B V P.f x) :
    auxiliaryForm c x a v.val = Bochner.connectionForm g H x a v.val := by
  have hv : bundleD (B := B) (V := V) P.f x v.val = 0 := v.property
  rw [auxiliary_eval, hv, map_zero, sub_zero]

theorem auxiliary_induces : Bochner.Induces g H (auxiliaryForm c) where
  alternating x v := by
    change Global.val (auxiliaryTwo c) x ![v,v] = 0
    have h := swap_two (Global.val (auxiliaryTwo c) x) v v
    linarith
  restricts x a b := (auxiliary_vertical c x a.val b).trans
    ((Bochner.connectionForm_induces g H).restricts x a b)
  orthogonal x a b := (auxiliary_vertical c x (H.lift x a) b).trans
    ((Bochner.connectionForm_induces g H).orthogonal x a b)

theorem auxiliary_corrected : Corrected c (auxiliaryTwo c) 0 := by
  intro x a b
  change auxiliaryForm c x (H.lift x a) (H.lift x b) +
    bilinear (realPotential c x) a b = 0
  rw [auxiliary_eval, H.right, H.right, sub_add_cancel]
  simp only [Bochner.connectionForm, LinearMap.compl₁₂_apply, verticalProjection_horizontal,
    map_zero]

/-- The factor equations required by the anomaly proof, with no use of
a closed extension or the descent of a correction to the base. -/
def auxiliaryFactors
    (m : (x : X) → Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs) :
    FactorData (inducedJ P H) (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (fiberHermitian P g) m (auxiliaryForm c) 0 L :=
  factors c hs (auxiliaryTwo c) 0 (auxiliary_corrected c) m (auxiliary_induces c) hf hg

end Hamiltonian
end NonlinearBKNMorphism.Graphs
