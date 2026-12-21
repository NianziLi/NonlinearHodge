import NonlinearBKNMorphism.Geometry.Vertical.ComplexCovariant
import NonlinearBKNMorphism.Geometry.Vertical.CompareFiber

/-!
# Restriction of the descended connection to each fiber

Both type components of the supplied fiber symbols are allowed here.
In particular neither torsion freeness nor a fiber Dolbeault condition
enters this restriction result.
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
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.Vertical.Native


set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IX" => 𝓘(ℝ,B × E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)



open NzLean.ComplexGeometry.AssociatedBundle
local instance realFiberRestriction : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance finiteFiberRestriction : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E

namespace FiberConnection

variable (L : Native.FiberConnection P E) (A : AlmostConnection P) (D : QuotientDbar P)
    {x : X} (U : ∀ y, P.T10 y)

def fiberValue (i : X) (x : X) (v : RealT B E x) : E :=
  let C := L.chart i
  let w := fiberComponentD B E C.g x v
  fderiv ℝ (C.components U) (C.c x) (0,w) + L.symbol i (C.c x) w (components C id U x)

theorem covariant_vertical (i : X) (h : x ∈ (L.chart i).c.source)
    (hU : SmoothComplexAt B E (fun y => (U y).val) x)
    (v : RealT B E x) (hv : bundleD (B := B) (V := E) P.f x v = 0) :
    (L.chart i).frame h (L.covariant (E := B × E) A D id U x v) = L.fiberValue U i x v := by
  let C := L.chart i
  let w : B × E := v
  have e₁ := direction_fst (E := B × E) C id (s := x) h mdifferentiableAt_id w
  have e₂ := direction_snd (E := B × E) C id (s := x) h mdifferentiableAt_id w
  have hp : projected (P := P) (B := B) id x w = 0 := by
    rw [projected,mfderiv_id]
    exact hv
  rw [hp] at e₁
  rw [mfderiv_id] at e₂
  have e : direction C id x w = (0,fiberComponentD B E C.g x v) :=
    Prod.ext (e₁.trans (map_zero (mfderiv IC IC C.d (P.f x)))) e₂
  have hd := component_deriv C U h hU
  have eq := L.covariant_frame (E := B × E) A D id U i h mdifferentiableAt_id hd.1 w
  refine eq.trans ?_
  change mder (components C id U) x w + matrix C A D (L.symbol i) x
    (direction C id x w) (components C id U x) = _
  rw [hd.2 w,e,vertical_matrix C A D h]
  rfl

theorem complexCovariant_vertical (i : X) (h : x ∈ (L.chart i).c.source)
    (hU : SmoothComplexAt B E (fun y => (U y).val) x) (a : verticalC P x) :
    (L.chart i).frame h (L.complexCovariant (E := B × E) A D id U x a.val) =
      splitC false (L.fiberValue U i x (vr a.val)) (L.fiberValue U i x (vi a.val)) := by
  have h0 : cMap (bundleD (B := B) (V := E) P.f x) a.val = 0 := a.property
  have hr : bundleD (B := B) (V := E) P.f x (vr a.val) = 0 := congrArg vr h0
  have hi : bundleD (B := B) (V := E) P.f x (vi a.val) = 0 := congrArg vi h0
  have he := L.complexCovariant_apply (E := B × E) A D id U x a.val
  refine (congrArg ((L.chart i).frame h) he).trans ?_
  rw [map_smul,map_add,map_smul]
  exact congrArg₂ (splitC false) (L.covariant_vertical A D U i h hU _ hr)
    (L.covariant_vertical A D U i h hU _ hi)

end FiberConnection
end NonlinearBKNMorphism.Vertical.Native
