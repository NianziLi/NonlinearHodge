import NonlinearBKNMorphism.Geometry.Correspondence.UnifiedCharts
import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicSourceMetric

/-!
# The source metric for arbitrary relative dimension

For discrete fibers the vertical and the curvature contributions
both vanish. In positive dimension the real curvature identity on
the holomorphic axes supplies the type of the coupling form.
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
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}

open Bochner GeometricData

open Subfibrations SmoothMorphism
namespace UnifiedCharts

variable [FiniteDimensional ℝ B] {η : Subfibrations.TwoForm B S}

theorem discrete_zero [Subsingleton F]
    (g : FiberwiseKahlerMetric P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x))
    (m : FiberComoment B V P.f) (x : X) (v w : RealT B V x) :
    auxiliaryForm (discrete g θ θbar q m).presentation x v w = 0 := by
  let d := discrete g θ θbar q m
  have hz (a b : B) : bilinear (realPotential d.presentation x) a b = 0 := by
    let t := d.presentation x
    change t.μ (⁅real t.A t.D a,real t.A t.D b⁆) = 0
    exact map_zero t.μ
  rw [auxiliary_eval]
  change g.omegaRel.form x (verticalPart P H x v) (verticalPart P H x w) -
    bilinear (realPotential d.presentation x) _ _ = 0
  rw [hz,DiscreteFiber.vertical_zero q x (verticalPart P H x w),map_zero,sub_zero]

theorem discrete_type [Subsingleton F]
    (g : FiberwiseKahlerMetric P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x))
    (m : FiberComoment B V P.f) :
    TypeEleven (Thurston.split H) (discrete g θ θbar q m).coupling := by
  intro x v w
  exact (discrete_zero g θ θbar q m x _ _).trans (discrete_zero g θ θbar q m x v w).symm

/-- The Kähler source metric induced by a Kähler base metric, for use
in the degree and flatness criterion of the morphism theorem. -/
def sourceMetricOfOperators [FiniteDimensional ℂ F] [CompactSpace X]
    {m : FiberComoment B V P.f} (q : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
    (hp : m.Parallel H) (he : Equivariant g m)
    (hl : RelativeLaw g m) (hw : PreservesFiberForm g H)
    (h : ∀ x, (q x).coordinates.Harmonic θ θbar)
    (b : Subfibrations.Hermitian (baseComplex B S) η) (d : ClosedTwo η) :
    Thurston.Metric H := by
  classical
  by_cases hf : Nontrivial F
  · exact HarmonicCharts.sourceMetricOfCoordinates q hp he hl hw
      (fun x => (q x).harmonic_iff.mpr (h x)) b d
  · let _ := not_nontrivial_iff_subsingleton.mp hf
    let a := fun x => (q x).coordinates
    let t := discrete g θ θbar a m
    exact Thurston.metric t.induces t.smooth t.closed (discrete_type g θ θbar a m) b d

end UnifiedCharts

end NonlinearBKNMorphism.Graphs.Hamiltonian
