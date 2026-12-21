import NonlinearBKNMorphism.Geometry.HarmonicMetric.BracketTransport
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalGenerator

/-!
# The curvature equation in an adapted chart

The bracket of the doubled real generators in the manifold is read
as the vertical bracket of the two Higgs coefficients. This gives an
identity on a neighborhood of the center of the chart.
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
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42

namespace NonlinearBKNMorphism.HarmonicMetric.VerticalDet

open Graphs Graphs.ComplexCoordinates Bochner

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y} {D : QuotientDbar P}

local notation "IR" => 𝓘(ℝ,B × E)

open VectorField Coupling Coupling.Global Graphs.Hamiltonian

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)

/-- The doubled geometric generator has no base component and its
fiber component is precisely the difference of the Higgs coefficients. -/
theorem generator_push (i : X) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (v : B) {t : X} (ht : t ∈ (C.atPoint i).e.source) :
    (0, generatorCoeff C hC i θ θbar v ((C.atPoint i).e t)) =
      realD (B × E) (B × E) (C.atPoint i).e t
        (((2:ℝ) • realGenerator θ θbar (P.f i) v) t) := by
  let c := C.product hC i
  let q := Graphs.Hamiltonian.intrinsic θ θbar t (baseAxis (P.f i) v (P.f t))
  have hq : realVertical P t q = realRepresentative t q := by
    apply Subtype.ext
    exact congrArg (fun z : P.T10 t => vr z.val) (graph10_representative t q).symm
  have e : generatorCoeff C hC i θ θbar v (c.c t) = (2:ℝ) • c.frame ht q := by
    have h := generatorCoeff_eq C hC i θ θbar ((C.atPoint i).e.map_source ht) v
    erw [(C.product hC i).frame_read] at h
    rw [(C.atPoint i).e.left_inv ht, (C.projects i t ht).2] at h
    exact h
  change (0, generatorCoeff C hC i θ θbar v (c.c t)) =
    realD (B × E) (B × E) (C.atPoint i).e t ((2:ℝ) • (realVertical P t q).val)
  rw [e, hq]
  erw [map_smul (realD (B × E) (B × E) (C.atPoint i).e t) (2:ℝ),
    total_vertical C hC i ht q]
  exact Prod.ext (smul_zero (2:ℝ) : (2:ℝ) • (0:B) = 0).symm rfl

/-- Transfer the geometric curvature identity to an identity of local
fields over the adapted chart, with both real generators normalized. -/
theorem curvature_bracket (x : X) (A : AlmostConnection P) (H : RealConnection B E P.f)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D) (hA : RelativeLift A)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (hb : SmoothConjugateField P θbar)
    (hθ : (realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x b => (P.T01 x).mkQ (θbar x (baseBar b)).val))
    (v w : B)
    (hbr : curvatureAxis H (P.f x) (axisCoord (P.f x) v) (axisCoord (P.f x) w) =ᶠ[𝓝 x]
      mlieBracket IR
        ((2:ℝ) • realGenerator θ θbar (P.f x) (axisCoord (P.f x) (Complex.I • v)))
        ((2:ℝ) • realGenerator θ θbar (P.f x) (axisCoord (P.f x) (Complex.I • w)))) :
    curvature (horizontal C hC x A) (direction (P := P) x v) (direction (P := P) x w)
      =ᶠ[𝓝 ((C.atPoint x).e x)]
      vbracket (generatorCoeff C hC x θ θbar (axisCoord (P.f x) (Complex.I • v)))
        (generatorCoeff C hC x θ θbar (axisCoord (P.f x) (Complex.I • w))) := by
  let c := C.product hC x
  let a := fun b : B => axisCoord (P.f x) (Complex.I • b)
  let Y := fun b => (2:ℝ) • realGenerator θ θbar (P.f x) (a b)
  let U := fun b => generatorCoeff C hC x θ θbar (a b)
  have hx : x ∈ c.c.source := C.mem x
  have h : Tendsto c.c.symm (𝓝 (c.c x)) (𝓝 x) := by
    have e := (c.c.continuousAt_symm (c.c.map_source hx)).tendsto
    rwa [c.c.left_inv hx] at e
  rw [direction_eq C hC x v, direction_eq C hC x w]
  filter_upwards [c.c.open_target.eventually_mem (c.c.map_source hx), h.eventually hbr]
    with y hy he
  let t := c.c.symm y
  have ht : t ∈ c.c.source := c.c.map_target hy
  have d (b : B) : ContDiffAt ℝ ∞ (U b) (c.c t) :=
    (generatorCoeff_regular_of_integrable C hC x θ θbar hb hθ hU
      (c.c.map_source ht) (a b)).1
  have e : curvature (horizontal C hC x A) (axisCoord (P.f x) v) (axisCoord (P.f x) w)
      (c.c t) = vbracket (U v) (U w) (c.c t) := by
    have r := read_curvature C hC x A H ha hd hA ht (axisCoord (P.f x) v) (axisCoord (P.f x) w)
    change curvatureAxis H (P.f x) (axisCoord (P.f x) v) (axisCoord (P.f x) w) t =
      mlieBracket IR (Y v) (Y w) t at he
    rw [he] at r
    have push (b : B) (z : X) (hz : z ∈ c.c.source) :
        (0, U b (c.c z)) = realD (B × E) (B × E) c.c z (Y b z) :=
      generator_push C hC x θ θbar (a b) hz
    have s := read_component c ht 0 0 (d v) (d w) (push v) (push w)
    exact r.trans s.symm
  rw [show c.c t = y from c.c.right_inv hy] at e
  exact e

end NonlinearBKNMorphism.HarmonicMetric.VerticalDet
