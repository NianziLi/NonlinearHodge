import NonlinearBKNMorphism.Geometry.Correspondence.FiberIsotropy
import NonlinearBKNMorphism.Geometry.Correspondence.DirectImageGenerators
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothColumns

/-!
# A fiberwise Killing field in coordinates

The test for the Lie derivative uses no inner product on the model itself.
In particular it makes sense on the product model with the maximum norm.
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

set_option maxHeartbeats 1100000

universe u v w z

open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling Coupling.Global Graphs Graphs.ComplexCoordinates
open Graphs.Hamiltonian Graphs.Hamiltonian.AdaptedCoordinates Graphs.SmoothMorphism
open Bochner VectorField NonlinearHodge.PaperGeometry.MultiComplexRegularity

section General
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

/-- The Lie derivative of the Riemannian metric on a fiber vanishes.
A test consists of a fiber parametrization with complex-linear
differential, the pullback metric and the representative of the
real field in those coordinates. -/
def FiberKillingModel (g : FiberwiseKahlerMetric P) (s : S)
    (Z : (x : {y : X // P.f y = s}) → P.T10 x.val) : Prop :=
  ∀ (p : E → X) (z : E) (W : E → E) (k : E → E → E → ℝ),
    (∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B × E) ∞ p y ∧
      ∃ (hy : P.f (p y) = s) (e : E ≃ₗ[ℝ] verticalSpace B E P.f (p y)),
        (∀ a, (e a).val = Global.D E (B × E) p y a) ∧
        (∀ a, e (Complex.I • a) = P.J (p y) (e a)) ∧
        e (W y) = realRepresentative _ (Z ⟨p y,hy⟩) ∧
        ∀ a b, k y a b = g.omegaRel.form (p y) (e a) (P.J (p y) (e b))) →
    ∀ a b, fderiv ℝ (fun q => k q a b) z (W z) -
      k z (lieBracket ℝ W (fun _ => a) z) b -
      k z a (lieBracket ℝ W (fun _ => b) z) = 0

end General

variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

local instance killingChartBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance killingChartDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local instance killingChartComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

open Graphs

local instance killingChartComplexDim : FiniteDimensional ℂ E :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ E

variable (g : FiberwiseKahlerMetric P)

theorem fiberKillingModel_iff (s : S) (Z : FiberSections P s) :
    FiberKillingModel g s Z ↔ FiberKilling g s Z := Iff.rfl

namespace KillingChart

variable {s : S} (Z : FiberSections P s) (C : ProductChart P E) {x : X}

/-- A field specified only on a fiber, extended by zero for evaluating
coordinate germs on that same fiber. -/
def extend (y : X) : P.T10 y := by
  classical
  exact if h : P.f y = s then Z ⟨y,h⟩ else 0

theorem extend_eq (h : P.f x = s) : extend Z x = Z ⟨x,h⟩ := by
  classical
  simp [extend,h]

def field (t : B) (w : E) := C.components (extend Z) (t,w)

/-- Only differentiability in the fiber directions is needed. -/
def Regular : Prop :=
  ∀ x, P.f x = s → ∃ C : ProductChart P E, x ∈ C.c.source ∧
    DifferentiableAt ℝ (field Z C (C.c x).1) (C.c x).2

def metric (t : B) (w : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let J := (ContinuousLinearMap.lsmul ℝ ℂ (E := E) Complex.I).toLinearMap
  LinearMap.toContinuousLinearMap
    { toFun a := ((MetricChart.omega C g (t,w) a).comp J).toContinuousLinearMap
      map_add' a b := by
        ext v
        exact congrArg (fun L : E →ₗ[ℝ] ℝ => L (J v)) (map_add (MetricChart.omega C g (t,w)) a b)
      map_smul' r a := by
        ext v
        exact congrArg (fun L : E →ₗ[ℝ] ℝ => L (J v)) (map_smul (MetricChart.omega C g (t,w)) r a) }

theorem metric_eq (t : B) (w v a : E) :
    metric g C t w v a = (MetricChart.pairing C g (t,w) v a).re := rfl

theorem metric_smooth (hx : x ∈ C.c.source) :
    ContDiffAt ℝ ∞ (metric g C (C.c x).1) (C.c x).2 := by
  refine contDiffAt_clm_of_apply _ _ fun a => contDiffAt_clm_of_apply _ _ fun b => ?_
  have h := MetricChart.omega_smooth C g (C.c.map_source hx) a (Complex.I • b)
  exact h.comp (C.c x).2 (contDiffAt_const.prodMk contDiffAt_id)

theorem test (hZ : FiberKilling g s Z) (hs : P.f x = s) (hx : x ∈ C.c.source) :
    ∀ a b, metricLie (fun w u v => metric g C (C.c x).1 w u v)
      (field Z C (C.c x).1) (C.c x).2 a b = 0 := by
  subst s
  apply fiber_killing_coordinates g (extend Z) C hx
  have h : (fun y : {y : X // P.f y = P.f x} => extend Z y.val) = Z := by
    funext y
    exact extend_eq Z y.property
  rw [h]
  exact hZ

theorem read_field (hs : P.f x = s) (hx : x ∈ C.c.source) :
    field Z C (C.c x).1 (C.c x).2 =
      realD (B × E) E C.g x (realVertical P x (Z ⟨x,hs⟩)).val := by
  change C.components (extend Z) (C.c x) = _
  rw [C.components_frame (extend Z) hx, extend_eq Z hs,realVertical_eq]
  generalize Z ⟨x,hs⟩ = v
  rw [← graph10_representative _ v,realRepresentative_graph10]
  exact C.coordinate_graph hx _

theorem read_metric (hx : x ∈ C.c.source) (a b : verticalSpace B E P.f x) :
    metric g C (C.c x).1 (C.c x).2 (realD (B × E) E C.g x a.val)
      (realD (B × E) E C.g x b.val) = g.omegaRel.form x a (P.J x b) := by
  have h := MetricChart.pairing_frame C g hx (graph10 P x a) (graph10 P x b)
  rw [realRepresentative_graph10,realRepresentative_graph10] at h
  have e (v : verticalSpace B E P.f x) :
      realD (B × E) E C.g x v.val = C.frame hx (graph10 P x v) := (C.coordinate_graph hx v).symm
  rw [e,e]
  exact h

/-- Fiberwise differentiability follows from any smooth local extension
of the fiber field. The extension need not agree on different charts. -/
theorem regular_of_extension
    (h : ∀ x, P.f x = s → ∃ A : (y : X) → P.T10 y,
      SmoothComplexAt B E (fun y => (A y).val) x ∧
        ∀ᶠ y in 𝓝 x, ∀ hy : P.f y = s, Z ⟨y,hy⟩ = A y) : Regular Z := by
  intro x hx
  obtain ⟨C,hc⟩ := product_at P x
  obtain ⟨A,ha,he⟩ := h x hx
  refine ⟨C,hc,?_⟩
  have da := (C.components_smooth A hc ha).differentiableAt (by simp)
  let i := fun w : E => ((C.c x).1,w)
  have di : DifferentiableAt ℝ i (C.c x).2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hk : Tendsto (C.c.symm ∘ i) (𝓝 (C.c x).2) (𝓝 x) := by
    have ht : Tendsto i (𝓝 (C.c x).2) (𝓝 (C.c x)) := di.continuousAt.tendsto
    have hp := (C.c.symm.continuousAt (C.c.map_source hc)).tendsto.comp ht
    rwa [C.c.left_inv hc] at hp
  apply (da.comp (C.c x).2 di).congr_of_eventuallyEq
  filter_upwards [di.continuousAt.eventually (C.c.open_target.eventually_mem (C.c.map_source hc)),
    hk.eventually he] with w hw ew
  have hy : P.f (C.c.symm (i w)) = s := by
    rw [C.projection hw]
    change C.d.symm (C.c x).1 = s
    rw [(C.over x hc).2,C.d.left_inv (C.over x hc).1,hx]
  change C.components (extend Z) (i w) = C.components A (i w)
  unfold ProductChart.components
  simp only [Function.comp_apply] at ew
  rw [extend_eq Z hy,ew hy]

/-- The real generators themselves meet the differentiability condition
without an additional hypothesis on the whole real space. -/
theorem regular_intrinsic {θ : AlmostHiggsField P} (r : RealFormData P θ) (s : S) (a : B) :
    Regular (P := P) (s := s) (fun y => Hamiltonian.intrinsic θ r.conjugate y.val a) := by
  apply regular_of_extension
  intro x hx
  obtain ⟨A,hA,_,U,hU,hxU,he⟩ :=
    r.frame_expansion.direct_sections s (axisCoord s a) x (by rw [hx]; exact mem_chart_source _ _)
  refine ⟨A,hA,?_⟩
  filter_upwards [hU.eventually_mem hxU] with y hy
  intro h
  have e := he y hy (by rw [h]; exact mem_chart_source _ _)
  change Hamiltonian.intrinsic θ r.conjugate y (baseAxis s (axisCoord s a) (P.f y)) = _ at e
  rw [h,GeometricData.center_axis] at e
  exact e

theorem axis_same {y : X} (hx : x ∈ C.c.source) (hy : y ∈ C.c.source)
    (e : P.f x = P.f y) : (C.c x).1 = (C.c y).1 := by rw [(C.over x hx).2,(C.over y hy).2,e]

theorem read_after_map {D F M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M]
    (f : M → X) (p : D → M) {y : D}
    (hf : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,B × E) ∞ f (p y))
    (hp : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ p y)
    (hc : f (p y) ∈ C.c.source) (a : D) :
    fderiv ℝ (C.g ∘ (f ∘ p)) y a =
      realD (B × E) E C.g (f (p y)) (realD F (B × E) f (p y) (realD D F p y a)) := by
  rw [← realD_model, realD_comp y ((C.fiberAt hc).mdifferentiableAt (by simp))
    ((hf.comp y hp).mdifferentiableAt (by simp)), realD_comp y
      (hf.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))]
  rfl

end KillingChart
end NonlinearBKNMorphism.HarmonicMetric
