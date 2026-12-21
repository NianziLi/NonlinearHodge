import NonlinearBKNMorphism.Geometry.Correspondence.GeometricHarmonic
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# Horizontal lifts and the Higgs field in adapted coordinates

The real generator is half of the difference between the two fields.
The unnormalized complex-linear part of its chart coefficient therefore
recovers the original Higgs field. The result holds throughout a chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.HolomorphicAxes

open Coupling Sections LocalField TopologicalSpace Global
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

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
  {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}
  {m : FiberComoment B V P.f} (d : HolomorphicAxes H θ θbar m x U ι)
  (i : ι) {t : B × F} (ht : t ∈ U)

local notation "p₀" => d.coordinates.charts.p i
local notation "D₀" => D (B × F) (B × V) p₀ t
local notation "axis" a:max => baseAxis (P.f x) (axisCoord (P.f x) a) (P.f (p₀ t))

include ht

/-- The model base vector transported to the current point depends
complex linearly on the centered coordinate direction. -/
theorem axis_I (a : B) :
    axis (Complex.I • a) = Complex.I • axis a := by
  let _ : IsManifold 𝓘(ℝ, B) ∞ S := realBaseSmooth B S
  let s := P.f x
  let y := P.f (p₀ t)
  let c := chartAt B s
  have hy : y ∈ c.source := d.coordinates.region _ (d.coordinates.charts.covers i ht)
  have hm := c.map_source hy
  have hc : MDifferentiableAt 𝓘(ℂ, B) 𝓘(ℂ, B) c.symm (c y) :=
    (mdifferentiable_chart (I := 𝓘(ℂ, B)) s).symm.mdifferentiableAt hm
  have hr : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B) c.symm (c y) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, B)) (x := s) (n := ∞)).contMDiffAt
      (c.open_target.mem_nhds hm)).mdifferentiableAt (by simp)
  have e (b : B) : axisCoord (P.f x) b = b :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ, B)) (x := P.f x)) b
  rw [e, e]
  exact Subfibrations.complexJ_mfderiv hc hr a

theorem push_lift (a : B) :
    D₀ (a,(d.pair.Γ a i).val t) = H.lift (p₀ t) (axis a) :=
  d.lift a i t ht

theorem push_lift_I (a : B) :
    D₀ (Complex.I • a,(d.pair.Γ (Complex.I • a) i).val t) =
      (Graphs.inducedJ P H).J (p₀ t) (D₀ (a,(d.pair.Γ a i).val t)) := by
  rw [d.push_lift i ht, d.push_lift i ht, d.axis_I i ht]
  exact (splitJ_lift P H _ _).symm

theorem push_theta (a : B) :
    D₀ (0,(d.pair.coefficients i).theta t a) =
      ((realHiggs P θ).theta (p₀ t) (axis a)).val := by
  have e : ((0 : B),(d.pair.coefficients i).theta t a) =
      (0,(d.pair.R a i).val t) - (0,Complex.I • (d.pair.R (Complex.I • a) i).val t) :=
    Prod.ext (sub_zero _).symm rfl
  rw [e, map_sub, d.coordinates.hol i t ht, d.gen a i t ht, d.gen (Complex.I • a) i t ht]
  unfold realGenerator
  rw [d.axis_I i ht, (Graphs.inducedJ P H).vertical, ← realVertical_I]
  change _ = (realVertical P (p₀ t) (θ.field (p₀ t) (axis a))).val
  rw [(intrinsic_parts (θbar := θbar) (p₀ t) (axis a)).1]
  rfl

end NonlinearBKNMorphism.Graphs.Hamiltonian.HolomorphicAxes
