import NonlinearBKNMorphism.Geometry.Subfibrations.ParameterFunction
import NonlinearBKNMorphism.Geometry.Subfibrations.ParameterFrame
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-! Smooth parametrizations of the Hamiltonian domain by fiber functions. -/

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
local instance parFunctionModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance parFunctionModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance parFunctionSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance parFunctionSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open Graphs VectorField GeometricData
variable (m : FiberComoment B V P.f)
local notation "μ" => comoment P p m hp


local notation "J" => ℝ × D
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "K" => ContMDiffMap 𝓘(ℝ,V) 𝓘(ℝ,ℝ) Y ℝ ∞

/-- A smooth family of Hamiltonian fields with Hamiltonian functions in a fixed
trivialization. Constants need not be normalized. -/
structure FunctionCoordinates (hp : ContMDiff IM IS ∞ p) (y : M) (A : C → E) where
  field : (x : X) → K →ₗ[ℝ] TangentSpace IX x
  admissible : ∀ b, m.Admissible (fun x => field x b) (p y)
  regular : ∀ b : M → K,
    (∀ v, ContMDiffAt ((IV).prod IM) IR ∞ (fun t : Y × M => b t.2 t.1) (v,y)) →
    ∀ x, P.f x = p y → ContMDiffAt ((IM).prod IX) (ModelWithCorners.tangent IX) ∞
      (fun t : M × X => (⟨t.2,field t.2 (b t.1)⟩ : TangentBundle IX X)) (y,x)
  a : Y × M → ℝ
  smooth : ContMDiff ((IV).prod IM) IR ∞ a
  read : letI := atlas P p hp
         ∀ᶠ z in 𝓝 y, ∀ t : C, π₁ t = z → ∀ b : K, (∀ v, b v = a (v,z)) →
           realD E (B × V) π₂ t (A t) = field t.val.2 b

def InFunctions : Prop :=
  letI := atlas P p hp
  letI := manifold P p hp
  ∀ r (A : C → E), (μ).Admissible A r → ∀ y, y ∈ (chartAt D r).source →
    Nonempty (FunctionCoordinates P p m hp y A)

namespace FunctionCoordinates
variable {P p m hp} {y : M} {A : Cartesian p P.f → D × V} (d : FunctionCoordinates P p m hp y A)

/-- The single fixed function and the moving divided differences form a
linear family indexed by the base model plus one real coordinate. -/
def coordinates (R : Y × M → D →L[ℝ] ℝ)
    (hr : ∀ z, ContMDiff IV 𝓘(ℝ,D →L[ℝ] ℝ) ∞ (fun v => R (v,z))) (z : M) :
    J →ₗ[ℝ] K where
  toFun w := ⟨fun v => w.1 * d.a (v,y) + R (v,z) w.2,
    (contMDiff_const.mul (d.smooth.comp (contMDiff_id.prodMk contMDiff_const))).add
      ((hr z).clm_apply contMDiff_const)⟩
  map_add' w u := by
    apply Subtype.ext
    funext v
    change (w.1+u.1) * d.a (v,y) + R (v,z) (w.2+u.2) =
      w.1 * d.a (v,y) + R (v,z) w.2 + (u.1 * d.a (v,y) + R (v,z) u.2)
    rw [map_add]
    ring
  map_smul' r w := by
    apply Subtype.ext
    funext v
    change (r * w.1) * d.a (v,y) + R (v,z) (r • w.2) =
      r * (w.1 * d.a (v,y) + R (v,z) w.2)
    rw [map_smul,smul_eq_mul]
    ring

omit [T2Space M] [SecondCountableTopology M] in
theorem parameterFrame (R : Y × M → D →L[ℝ] ℝ)
    (hr : ∀ z, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ (fun v => R (v,z)))
    (hs : ∀ v, ContMDiffAt ((IV).prod IM) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ R (v,y))
    (ha : ∀ᶠ z in 𝓝 y, ∀ v, d.a (v,z) = d.a (v,y) + R (v,z) (chartAt D y z - chartAt D y y)) :
    Nonempty (ParameterFrame P p m hp y A) := by
  let l := d.coordinates R hr
  let u := fun z => ((1 : ℝ),chartAt D y z - chartAt D y y)
  refine ⟨⟨fun z x => (d.field x).comp (l z),fun z w => d.admissible (l z w),?_,u,?_,?_,?_⟩⟩
  · intro w
    apply d.regular (fun z => l z w)
    intro v
    have h₀ : ContMDiffAt ((IV).prod IM) IR ∞ (fun t : Y × M => d.a (t.1,y)) (v,y) :=
      d.smooth.contMDiffAt.comp (f := fun t : Y × M => (t.1,y)) _ (contMDiffAt_fst.prodMk contMDiffAt_const)
    exact (contMDiffAt_const.mul h₀).add ((hs v).clm_apply contMDiffAt_const)
  · have h₁ : ContMDiffAt IM IM ∞ (chartAt D y) y :=
      contMDiffOn_chart.contMDiffAt ((chartAt D y).open_source.mem_nhds (mem_chart_source _ _))
    exact contMDiffAt_const.prodMk_space (h₁.sub contMDiffAt_const)
  · intro z x
    apply congrArg (d.field x)
    apply Subtype.ext
    funext v
    change 1 * d.a (v,y) + R (v,z) (chartAt D y y - chartAt D y y) =
      1 * d.a (v,y) + R (v,y) (chartAt D y y - chartAt D y y)
    simp
  · let _ := atlas P p hp
    filter_upwards [d.read,ha] with z hz h
    intro t ht
    exact hz t ht (l z (u z)) fun v => by
      change 1 * d.a (v,y) + R (v,z) _ = _
      rw [one_mul,h]

end FunctionCoordinates

omit [T2Space M] [SecondCountableTopology M] in
theorem InFunctions.frames (h : InFunctions P p hp m) : ParameterFrames P p hp m := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r A ha y hy
  obtain ⟨d⟩ := h r A ha y hy
  obtain ⟨R,hr,hs,hd⟩ := ParameterHadamard.exists_function_factor y d.smooth
  exact d.parameterFrame R hr hs hd

end NonlinearBKNMorphism.Subfibrations.Cartesian
