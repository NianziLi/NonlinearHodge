import NonlinearBKNMorphism.Geometry.Vertical.OperatorLaws

/-!
# Complexification of the vertical connection

This gives the complex-linear direction slot of the connection and its
pullback. The action on actual complex tangent vectors has exactly the
normalization of the first paper's scalar operator.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Vertical.Native
open Linearization Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]


open NzLean.ComplexGeometry.AssociatedBundle
open Complex

universe m n
namespace FiberConnection

variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M]
    (L : FiberConnection P W) (A : AlmostConnection P) (D : QuotientDbar P)
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}
    [IsManifold 𝓘(ℝ,B) ∞ S]

local notation "IE" => 𝓘(ℝ,E)

def complexCovariant (s : M) : CVec E →ₗ[ℂ] P.T10 (f s) :=
  let e := (L.chart (f s)).frame (L.mem (f s))
  let t : E →ₗ[ℝ] P.T10 (f s) := {
    toFun := L.covariant A D f σ s
    map_add' := fun b c => (L.direction_linear A D f σ s b c 1).1
    map_smul' := fun r b => (L.direction_linear A D f σ s b 0 r).2 }
  e.symm.toLinearMap.comp (reader ((e.toLinearMap.restrictScalars ℝ).comp t))

theorem complexCovariant_apply (s : M) (a : CVec E) :
    L.complexCovariant A D f σ s a =
      (2:ℂ)⁻¹ • (L.covariant A D f σ s (vr a) + I • L.covariant A D f σ s (vi a)) := by
  let e := (L.chart (f s)).frame (L.mem (f s))
  apply e.injective
  rw [map_smul,map_add,map_smul]
  exact LinearEquiv.apply_symm_apply e _

theorem complexCovariant_frame (i : X) (h : f s ∈ (L.chart i).c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components (L.chart i) f σ) s) (a : CVec E) :
    (L.chart i).frame h (L.complexCovariant A D f σ s a) =
      splitC false (localDerivative (L.chart i) A D f σ (L.symbol i) s (vr a))
        (localDerivative (L.chart i) A D f σ (L.symbol i) s (vi a)) := by
  rw [complexCovariant_apply,map_smul,map_add,map_smul,L.covariant_frame A D f σ i h hf hσ,
    L.covariant_frame A D f σ i h hf hσ]
  rfl

theorem complexCovariant_pullback (hf : MDifferentiableAt IE IX f s)
    (τ : ∀ x, P.T10 x) (he : ∀ᶠ t in 𝓝 s, σ t = τ (f t))
    (hτ : MDifferentiableAt IX 𝓘(ℝ,W)
      (components (L.chart (f s)) id τ) (f s)) (a : CVec E) :
    L.complexCovariant A D f σ s a =
      L.complexCovariant (E := B × V) A D id τ (f s)
        (vec (mfderiv IE IX f s (vr a)) (mfderiv IE IX f s (vi a))) := by
  rw [complexCovariant_apply,complexCovariant_apply,L.pullback A D f σ hf τ he hτ,
    L.pullback A D f σ hf τ he hτ]
  rfl

theorem complexCovariant_leibniz (U : ∀ y, P.T10 y) {x : X} (g : X → ℂ)
    (hU : MDifferentiableAt IX 𝓘(ℝ,W) (components (L.chart x) id U) x)
    (hg : MDifferentiableAt IX 𝓘(ℝ,ℂ) g x) (a : CVec (B × V)) :
    L.complexCovariant (E := B × V) A D id (fun y => g y • U y) x a =
      g x • L.complexCovariant (E := B × V) A D id U x a +
        tangentAction B V x a g • (show P.T10 (id x) from U x) := by
  have h (v : B × V) := L.leibniz (E := B × V) A D id U g x (s := x)
    (L.mem x) mdifferentiableAt_id hU hg v
  rw [complexCovariant_apply,complexCovariant_apply,h,h]
  have he : tangentAction B V x a g = (2:ℂ)⁻¹ * (mder (T := B × V) g x (vr a) +
      I * mder (T := B × V) g x (vi a)) := div_eq_inv_mul _ _
  rw [he,mul_smul,add_smul,mul_smul,smul_add I,smul_comm I (g x),add_add_add_comm,
    ← smul_add (g x),smul_add ((2:ℂ)⁻¹),smul_comm ((2:ℂ)⁻¹) (g x)]

end FiberConnection
end NonlinearBKNMorphism.Vertical.Native
