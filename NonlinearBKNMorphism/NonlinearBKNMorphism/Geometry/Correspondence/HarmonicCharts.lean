import NonlinearBKNMorphism.Geometry.Correspondence.ConjugateSmooth
import NonlinearBKNMorphism.Geometry.Correspondence.GeometricAction
import NonlinearBKNMorphism.Geometry.Correspondence.CouplingClosed

/-!
# Harmonic equations in product charts

The lifts and the real Higgs generators are expressed in local
coordinates. Their curvature and pseudo-curvature tensors, the relative
form and the original comoment are the geometric input. The domains and chart indices may vary
with the center. We construct
the Lie algebra action, and obtain a smooth closed coupling form with
zero basic correction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

attribute [local instance 100] LieRing.ofAssociativeRing

open Bochner
local instance chartsModule : Module ℝ (fields U ι) := inferInstance
local instance chartsTower : IsScalarTower ℝ ℂ (fields U ι) := inferInstance

/-- The geometric conditions on the two fields and the fiberwise
symplectic action, including the curvature domain in Assumption 4.2. -/
structure HarmonicCharts (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (U : X → Opens (B × F)) (ι : X → Type j) where
  moment : FiberComoment B V P.f
  charts : (x : X) → GeometricData g H θ θbar moment x (U x) (ι x)
  tensors : ∀ x i t, t ∈ U x → ∀ a b, ((charts x).data.coefficients i).tensors t.1 t.2 a b = 0
  vertical : RelativeLaw g moment
  parallel : moment.Parallel H
  preserves : PreservesFiberForm g H

namespace HarmonicCharts

variable {W : X → Opens (B × F)} {J : X → Type j} (q : HarmonicCharts g H θ θbar W J)

def presentation (x : X) : Presentation g H θ θbar x F
    (fields (W x) (J x)) (functions (W x)) (J x) :=
  (q.charts x).data.presentation

theorem flat (x : X) : (q.presentation x).Flat :=
  ((q.charts x).data.of_tensors (q.tensors x)).1

theorem higgs (x : X) : (q.presentation x).Higgs :=
  ((q.charts x).data.of_tensors (q.tensors x)).2

def action : CurvatureAction q.presentation q.moment :=
  GeometricData.action q.charts

include q in
theorem conjugate : SmoothConjugateField P θbar :=
  GeometricData.smooth_conjugate q.charts

variable [FiniteDimensional ℝ B]

def coupling : Subfibrations.TwoForm (B × V) X :=
  auxiliaryTwo q.presentation

theorem induces : Induces g H (fun x => bilinear (Global.val q.coupling x)) :=
  auxiliary_induces q.presentation

theorem corrected : Corrected q.presentation q.coupling 0 :=
  auxiliary_corrected q.presentation

theorem smooth : Subfibrations.SmoothTwo q.coupling :=
  q.action.auxiliary_smooth q.vertical

theorem closed : Subfibrations.ClosedTwo q.coupling :=
  q.action.auxiliary_closed q.preserves q.vertical q.parallel

theorem law : q.moment.HamiltonianLaw q.coupling :=
  (relativeLaw_iff q.induces).mp q.vertical

end HarmonicCharts

end NonlinearBKNMorphism.Graphs.Hamiltonian
