import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalLevi
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalLift
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalTransport

/-!
# The metric connection is orthogonal for the determinant Chern form

A relatively holomorphic horizontal lift preserving the original fiber
form preserves the Hermitian pairing. The mixed Levi identity for the
log determinant shows that the Chern form has zero mixed block with
respect to precisely this connection. The proof uses no fiber Einstein
equation.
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

omit [FiniteDimensional ℂ E] in
include ha hd hA hp in
theorem horizontal_isometric (i : X) :
    ActsIsometrically (C.product hC i) g (horizontal C hC i A) := by
  intro z hz v
  have d := horizontal_regular C hC i A hA hz v
  have e := (C.atPoint i).e.open_target.eventually_mem hz
  exact pairing_transport (C.product hC i) g H hp hz v (horizontal C hC i A v)
    (d.1.differentiableAt (by simp))
    (e.mono fun _ h => horizontal_pull C hC i A H ha hd h v) d.2

variable [IsManifold 𝓘(ℂ,B × E) 1 X]

include ha hd hA hp in
/-- Preservation of the fiber form implies orthogonality for ρ. -/
theorem chern_orthogonal (x : X) (v : B) (b : verticalSpace B E P.f x) :
    (detAtlas C hC hD g).c₁ x ![H.lift x v,b.val] = 0 := by
  let c := C.product hC x
  let d := (C.atPoint x).e
  have hx : x ∈ d.source := C.mem x
  have hy := d.map_source hx
  let a : B := mfderiv IC IC c.d (P.f x) v
  have hv : Linearization.baseD c.d.symm (d x).1 a = v := by
    have h : (d x).1 = c.d (P.f x) := (c.over x hx).2
    rw [h]
    exact c.base_left (c.over x hx).1 v
  have h₁ := horizontal_push C hC x A H ha hd hy a
  change (a,horizontal C hC x A a (d x)) = realD (B × E) (B × E) d (d.symm (d x))
    (H.lift (d.symm (d x)) (Linearization.baseD c.d.symm (d x).1 a)) at h₁
  rw [d.left_inv hx,hv] at h₁
  let u := graph10 P x b
  have h₂ := total_vertical C hC x hx (graph10 P x b)
  rw [realRepresentative_graph10] at h₂
  have h₃ := log_orthogonal c g (horizontal C hC x A)
    (fun _ hz w => (horizontal_regular C hC x A hA hz w).2)
    (fun _ hz => horizontal_I C hC x A hz)
    (horizontal_isometric C hC g H A ha hd hA hp x) hy a (c.frame hx u)
  refine (chern_chart C hC hD x g hx (H.lift x v) b.val).trans ?_
  rw [← h₁,h₂]
  exact mul_eq_zero_of_right _ h₃

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
