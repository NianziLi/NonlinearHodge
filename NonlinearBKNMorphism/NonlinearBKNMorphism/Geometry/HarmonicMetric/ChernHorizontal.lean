import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernOrthogonal
import NonlinearBKNMorphism.Geometry.HarmonicMetric.LeviCurvature

/-!
# Horizontal curvature of the metric on the vertical determinant

The horizontal block is computed from the vertical curvature field,
its vertical differential and the derivative of the fiber density.
In particular the Hamiltonian normalization for Theorem 1.5 can be
specified entirely in terms of a scalar action on vertical fields.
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

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Graphs.Hamiltonian Subfibrations

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B E P.f)
  (A : AlmostConnection P) (ha : InducesPartial P H A) (hd : InducesDbar P H D)
  (hA : RelativeLift A) (hp : PreservesFiberForm g H)

include ha hd hA hp in
private theorem horizontal_rate (i : X) (v : B) (y : B × E)
    (hy : y ∈ (C.atPoint i).e.target) :
    fderiv ℝ (logGram g (C.product hC i)) y (Complex.I • (v,horizontal C hC i A v y)) =
      2 * imaginaryDiv (fderiv ℝ (horizontal C hC i A v) y) := by
  let F := horizontal C hC i A
  let c := C.product hC i
  have hreg := horizontal_regular C hC i A hA hy v
  have h := log_deriv c g (y := y) hy _ _
    (horizontal_isometric C hC g H A ha hd hA hp i y hy (Complex.I • v))
  have hi : (fun z => F (Complex.I • v) (y.1,z)) =ᶠ[𝓝 y.2]
      fun z => Complex.I • F v (y.1,z) := by
    have ht : ContinuousAt (fun z => (y.1,z)) y.2 := continuousAt_const.prodMk continuousAt_id
    exact (ht.eventually ((C.atPoint i).e.open_target.eventually_mem hy)).mono
      fun _ hz => horizontal_I C hC i A hz v
  have he := hreg.2.hasFDerivAt.const_smul Complex.I
  have hj : fderiv ℂ (fun z => F (Complex.I • v) (y.1,z)) y.2 =
      Complex.I • fderiv ℂ (fun z => F v (y.1,z)) y.2 :=
    hi.fderiv_eq.trans he.fderiv
  change fderiv ℝ (logGram g c) y (Complex.I • v,F (Complex.I • v) y) =
    -2 * (DetMetric.detD E (fderiv ℂ (fun z => F (Complex.I • v) (y.1,z)) y.2)).re at h
  have e : F (Complex.I • v) y = Complex.I • F v y := horizontal_I C hC i A hy v
  rw [hj,e,map_smul (DetMetric.detD E),smul_eq_mul] at h
  refine h.trans ?_
  rw [divergence_read (hreg.1.differentiableAt (by simp)) hreg.2]
  simp [F]

/-- Coordinates of the given base vector in the preferred projection chart. -/
def direction (x : X) (v : B) : B := mfderiv IC IC (chartAt B (P.f x)) (P.f x) v

omit [FiniteDimensional ℂ E] in
include ha hd in
theorem lift_direction (x : X) (v : B) :
    realD (B × E) (B × E) (C.atPoint x).e x (H.lift x v) =
      (direction (P := P) x v,horizontal C hC x A (direction (P := P) x v)
        ((C.atPoint x).e x)) := by
  let c := C.product hC x
  let d := (C.atPoint x).e
  have hx : x ∈ d.source := C.mem x
  let a : B := direction (P := P) x v
  have hv : Linearization.baseD c.d.symm (d x).1 a = v := by
    have h : (d x).1 = c.d (P.f x) := (c.over x hx).2
    rw [h]
    exact c.base_left (c.over x hx).1 v
  have h₁ := horizontal_push C hC x A H ha hd (d.map_source hx) a
  change (a,horizontal C hC x A a (d x)) = realD (B × E) (B × E) d (d.symm (d x))
    (H.lift (d.symm (d x)) (Linearization.baseD c.d.symm (d x).1 a)) at h₁
  rw [d.left_inv hx,hv] at h₁
  exact h₁.symm

/-- The determinant action on the curvature vector field in an adapted
chart. Only fiber derivatives of that field and of the density occur. -/
def curvatureAction (x : X) (v w : B) : ℝ :=
  determinantAction (logGram g (C.product hC x))
    (curvature (horizontal C hC x A) (direction (P := P) x v) (direction (P := P) x w))
    ((C.atPoint x).e x)

variable [IsManifold 𝓘(ℂ,B × E) 1 X]

include ha hd hA hp in
/-- The horizontal Chern form is the curvature action on the metric
determinant with its Chern–Weil normalization. -/
theorem chern_horizontal (x : X) (v w : B) :
    (detAtlas C hC hD g).c₁ x ![H.lift x v,H.lift x w] =
      -(4 * Real.pi)⁻¹ * curvatureAction C hC g A x v w := by
  let c := C.product hC x
  have hx := C.mem x
  have hy := (C.atPoint x).e.map_source hx
  have hr := horizontal_regular C hC x A hA hy
  refine (chern_chart C hC hD x g hx (H.lift x v) (H.lift x w)).trans ?_
  rw [lift_direction C hC H A ha hd,lift_direction C hC H A ha hd]
  exact congrArg ((-(4 * Real.pi)⁻¹ : ℝ) * ·)
    (levi_curvature (H := horizontal C hC x A) (logGram_smooth g c hy)
      (fun b => (hr b).1) (fun b => (hr b).2)
      (fun b => ((C.atPoint x).e.open_target.eventually_mem hy).mono
        (horizontal_rate C hC g H A ha hd hA hp x b))
      (direction (P := P) x v) (direction (P := P) x w))

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
