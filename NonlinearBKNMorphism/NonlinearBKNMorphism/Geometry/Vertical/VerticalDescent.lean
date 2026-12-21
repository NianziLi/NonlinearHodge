import NonlinearBKNMorphism.Geometry.Vertical.AlongMaps

/-!
# Descent of the vertical derivative

A family of connections on the holomorphic tangent bundles of the
fibers determines a vertical derivative on X. The same definition
along a map M → X agrees with the pullback on every local extension.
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



/-- The connection supplied on the fibers. The only change law here
tests vertical directions. -/
structure FiberConnection (P : ComplexFiberBundleOver B V X S Y) (W : Type u)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] where
  chart : X → ProductChart P W
  mem : ∀ x, x ∈ (chart x).c.source
  symbol : X → B × W → W →L[ℝ] W →L[ℂ] W
  compatible : ∀ i j x, x ∈ (chart i).c.source → x ∈ (chart j).c.source →
    FiberChange ((chart i).transition (chart j)) (symbol i) (symbol j)
      ((chart i).c x) ((chart j).c x)

universe m n
namespace FiberConnection
variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M]
    (L : FiberConnection P W) (A : AlmostConnection P) (D : QuotientDbar P)
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}

local notation "IE" => 𝓘(ℝ,E)

/-- Regularity of the supplied family. -/
def Smooth : Prop := ∀ i, ContDiffOn ℝ ∞ (L.symbol i) (L.chart i).c.target

/-- The value in the actual vertical tangent fiber. -/
def covariant (s : M) (b : E) : P.T10 (f s) :=
  ((L.chart (f s)).frame (L.mem (f s))).symm
    (localDerivative (L.chart (f s)) A D f σ (L.symbol (f s)) s b)

variable [IsManifold 𝓘(ℝ,B) ∞ S]

/-- One may evaluate the derivative in *any* chart of the family. -/
theorem covariant_frame (i : X) (h : f s ∈ (L.chart i).c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components (L.chart i) f σ) s) (b : E) :
    (L.chart i).frame h (L.covariant A D f σ s b) =
      localDerivative (L.chart i) A D f σ (L.symbol i) s b := by
  have h₀ := L.mem (f s)
  have h₁ := (derivative_change (L.chart i) (L.chart (f s)) f σ h h₀ hf hσ).1
  rw [(L.chart (f s)).frame_change (L.chart i) h₀ h]
  unfold covariant
  rw [LinearEquiv.apply_symm_apply]
  exact (localDerivative_change _ _ A D f σ h₀ h hf h₁ (L.compatible _ _ _ h₀ h) b).symm

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
/-- An arbitrary local extension gives the same pullback derivative.
No extension is needed to define the left hand side. -/
theorem pullback (hf : MDifferentiableAt IE IX f s)
    (τ : ∀ x, P.T10 x) (he : ∀ᶠ t in 𝓝 s, σ t = τ (f t))
    (hτ : MDifferentiableAt IX 𝓘(ℝ,W)
      (components (L.chart (f s)) id τ) (f s)) (b : E) :
    L.covariant A D f σ s b =
      L.covariant (E := B × V) A D id τ (f s) (mfderiv IE IX f s b) := by
  let C := L.chart (f s)
  have ec : components C f σ =ᶠ[𝓝 s] (components C id τ) ∘ f := by
    filter_upwards [he] with t ht
    unfold components
    rw [ht]
    rfl
  have e := ec.mfderiv_eq (I := IE) (I' := 𝓘(ℝ,W))
  rw [mfderiv_comp s hτ hf] at e
  have h : direction C f s b = direction (E := B × V) C id (f s) (mfderiv IE IX f s b) := by
    unfold direction
    rw [mfderiv_comp s ((C.chartAt (L.mem (f s))).mdifferentiableAt (by simp)) hf]
    rfl
  apply (C.frame (L.mem (f s))).injective
  unfold covariant
  change C.frame _ ((C.frame _).symm _) = C.frame _ ((C.frame _).symm _)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change localDerivative C A D f σ (L.symbol (f s)) s b =
    localDerivative (E := B × V) C A D id τ (L.symbol (f s)) (f s) _
  unfold localDerivative
  rw [e,h,ec.eq_of_nhds]
  rfl

end FiberConnection

end NonlinearBKNMorphism.Vertical.Native
