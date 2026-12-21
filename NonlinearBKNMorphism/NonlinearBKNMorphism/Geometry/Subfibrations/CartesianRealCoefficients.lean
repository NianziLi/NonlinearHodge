import NonlinearBKNMorphism.Geometry.Correspondence.RealFormConjugation
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianCurvature

/-! # Smooth coefficients in a pulled real frame -/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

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
  (P : ComplexFiberBundleOver B V X S Y)

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance pullcoeffModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance pullcoeffModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance pullcoeffSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pullcoeffSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000

open Graphs VectorField
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators


open AdaptedCoordinates


variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

def complexDerivative (hp : ContMDiff IM IS ∞ p)
    (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p) (x : M) : D →ₗ[ℂ] B := by
  let L := realD D B p x
  have h (v : D) : L (Complex.I • v) = Complex.I • L v :=
    complexJ_mfderiv (hol x) ((hp x).mdifferentiableAt (by simp)) v
  exact
    { toFun := L
      map_add' := map_add L
      map_smul' := fun a b => by
        change L (a • b) = a • L b
        rw [← Complex.re_add_im a]
        simp only [add_smul,mul_smul,Complex.coe_smul,map_add,map_smul,h] }

variable {θ : AlmostHiggsField P} (d : RealFormData P θ)

def pullCoeff (hp : ContMDiff IM IS ∞ p)
    (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p) (i : M) (j : Fin (d.rank (p i)))
    (y : M) : D →ₗ[ℂ] ℂ :=
  (d.coeff (p i) j (p y)).comp (complexDerivative p hp hol y)

omit [T2Space M] [SecondCountableTopology M] in
theorem pullCoeff_regular (i : M) (j : Fin (d.rank (p i))) (r : M)
    (a : D) (y : M) (hy : p y ∈ d.patch (p i)) (hr : y ∈ (chartAt D r).source) :
    ContMDiffAt IM 𝓘(ℝ,ℂ) ∞
      (fun z => pullCoeff P p d hp hol i j z (baseAxis r a z)) y := by
  let e := Module.finBasis ℝ B
  let s := p y
  have hs : p y ∈ (chartAt B s).source := mem_chart_source B _
  let u := movedAxis (B := B) p r s a
  let L (z : M) := (d.coeff (p i) j (p z)).restrictScalars ℝ
  let A (z : M) := realD B B (chartAt B s).symm (chartAt B s (p z))
  let v (k : Fin (Module.finrank ℝ B)) (z : M) :=
    e.coord k (u z) • L z (A z (e k))
  have h : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ (fun z => ∑ k, v k z) y := by
    apply contMDiffAt_finsetSum (f := v)
    intro k _
    have hu : ContMDiffAt IM IS ∞ u y := movedAxis_smooth p hp hr hs a
    have he : ContMDiffAt IM 𝓘(ℝ,ℝ) ∞ (fun z => e.coord k (u z)) y :=
      ((e.coord k).toContinuousLinearMap.contDiff.contMDiff _).comp y hu
    exact he.smul ((d.regular (p i) j s (e k) (p y) hy hs).comp y (hp y))
  apply h.congr_of_eventuallyEq
  filter_upwards [(hp y).continuousAt.eventually ((chartAt B s).open_source.eventually_mem hs)]
    with z hz
  change L z (realD D B p z (baseAxis r a z)) = _
  rw [← unmove p hp hz a]
  change L z (A z (u z)) = _
  have hsum : ∑ k, e.coord k (u z) • e k = u z := e.sum_repr _
  exact (congrArg (fun w => L z (A z w)) hsum).symm.trans (by simp only [map_sum,map_smul,v])

end NonlinearBKNMorphism.Subfibrations.Cartesian
