import NonlinearBKNMorphism.Geometry.Correspondence.KillingPullback
import NonlinearBKNMorphism.Geometry.Linearization.IntrinsicHiggsJet
import NonlinearBKNMorphism.Geometry.HarmonicMetric.MomentVolume

/-!
# Infinitesimal isotropy on the vertical tangent space

At a zero, the connection coefficient drops out of the covariant derivative.
Testing the Killing equation on constant coordinate fields gives skewness
for the actual fiberwise Hermitian metric in an arbitrary product chart.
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

open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling Coupling.Global Graphs.Hamiltonian Graphs.Hamiltonian.AdaptedCoordinates
open Graphs.Hamiltonian.GeometricData Graphs.SmoothMorphism
open Bochner VectorField

local instance isotropyBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance isotropyDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local instance isotropyComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E


open Graphs

local instance isotropyComplexDim : FiniteDimensional ℂ E :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ E

variable (g : FiberwiseKahlerMetric P)

/-- The original Hermitian pairing on the holomorphic vertical tangent space. -/
def fiberPair (x : X) (a b : P.T10 x) : ℂ :=
  (fiberHermitian P g x).form (realVertical P x a) (realVertical P x b)

theorem fiberPair_re (x : X) (a b : P.T10 x) :
    (fiberPair g x a b).re =
      g.omegaRel.form x (realRepresentative x a) (P.J x (realRepresentative x b)) := by
  rw [fiberPair, fiberHermitian_re, realVertical_eq, realVertical_eq]

theorem fiberPair_smul_I (x : X) (a b : P.T10 x) :
    fiberPair g x a (Complex.I • b) = Complex.I * fiberPair g x a b := by
  rw [fiberPair, fiberPair, realVertical_I]
  exact (fiberHermitian P g x).linear_I _ _

variable {x : X} (U : (y : X) → P.T10 y) (C : ProductChart P E)
    (hx : x ∈ C.c.source)
    (hU : SmoothComplexAt B E (fun y => (U y).val) x)
    (hhol : P.FiberwiseHolomorphicAt U x)
    (hz : U x = 0)
    (hk : FiberKilling g (P.f x) (fun y => U y.val))

include hx hU hhol in
private theorem vertical_holomorphic :
    RelativeAt (C.components U) (C.c x) := by
  apply C.relative_of_bracket hx ((C.components_smooth U hx hU).differentiableAt (by simp)) _ hhol
  filter_upwards [C.c.open_source.mem_nhds hx] with y hy
  exact (C.components_frame U hy).symm

include hx hU hhol hz in
/-- The coordinate statement of Lemma 4.26 for any fiber connection. -/
theorem isotropy_derivative (N : FiberConnection P) (a : P.T10 x) :
    C.frame hx (N.cov x U a) = verticalD (C.components U) (C.c x) (C.frame hx a) := by
  have h := N.cov_formula C U hx hU (C.frame hx a)
  rw [C.constant_eq hx, LinearEquiv.symm_apply_apply, hz, map_zero, map_zero, add_zero,
    C.component_fiberD U (vertical_holomorphic U C hx hU hhol)] at h
  exact h

include hx hk in
theorem fiber_killing_coordinates :
    ∀ a b, metricLie (fun z v w => (MetricChart.pairing C g ((C.c x).1,z) v w).re)
      (fun z => C.components U ((C.c x).1,z)) (C.c x).2 a b = 0 := by
  apply hk (VerticalDet.slice C (C.c x).1)
  have i : ContinuousAt (fun z : E => ((C.c x).1,z)) (C.c x).2 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [i.eventually (C.c.open_target.eventually_mem (C.c.map_source hx))] with z hz
  have hp : P.f (C.c.symm ((C.c x).1,z)) = P.f x := by
    rw [C.projection hz]
    change C.d.symm (C.c x).1 = P.f x
    rw [(C.over x hx).2, C.d.left_inv (C.over x hx).1]
  have hs : Function.Surjective (MetricChart.back C hz) := by
    intro w
    refine ⟨C.frame (C.c.map_target hz) (graph10 P _ w),?_⟩
    exact (MetricChart.back_frame C hz (graph10 P _ w)).trans (realRepresentative_graph10 _ w)
  let e := LinearEquiv.ofBijective (MetricChart.back C hz)
    ⟨MetricChart.back_injective C hz,hs⟩
  refine ⟨VerticalDet.slice_smooth C hz,hp,e,fun a => (VerticalDet.slice_back C hz a).symm,
    MetricChart.back_complex C hz,?_,?_⟩
  · exact MetricChart.back_frame C hz _
  · intro a b
    exact (MetricChart.omega_eq C g hz a (Complex.I • b)).trans
      (congrArg (g.omegaRel.form _ (MetricChart.back C hz a)) (MetricChart.back_complex C hz b))

include hx hU hhol hz hk in
private theorem isotropy_real (N : FiberConnection P) (a b : P.T10 x) :
    (fiberPair g x (N.cov x U a) b).re + (fiberPair g x a (N.cov x U b)).re = 0 := by
  let W := fun z => C.components U ((C.c x).1,z)
  have zW : W (C.c x).2 = 0 := by
    change C.components U (C.c x) = 0
    rw [C.components_frame U hx,hz,map_zero]
  have d : DifferentiableAt ℂ W (C.c x).2 := (vertical_holomorphic U C hx hU hhol).fiber
  have k := fiber_killing_coordinates g U C hx hk (C.frame hx a) (C.frame hx b)
  have e (v : E) : lieBracket ℝ W (fun _ => v) (C.c x).2 =
      -verticalD (C.components U) (C.c x) v := by
    rw [lieBracket, zW, map_zero, zero_sub, d.fderiv_restrictScalars ℝ]
    rfl
  change metricLie _ W _ _ _ = 0 at k
  unfold metricLie at k
  rw [zW, map_zero, e, e, ← isotropy_derivative U C hx hU hhol hz N,
    ← isotropy_derivative U C hx hU hhol hz N] at k
  rw [fiberPair_re, fiberPair_re, ← MetricChart.pairing_frame C g hx,
    ← MetricChart.pairing_frame C g hx]
  simp only [MetricChart.pairing, map_neg, LinearMap.neg_apply, smul_neg, sub_neg_eq_add,
    zero_add] at k ⊢
  exact k

include hU hhol hz hk in
/-- Lemma 4.26 on the actual holomorphic tangent to a fiber. The identity
holds for the covariant derivative of a holomorphic Killing field at
a zero, with no unitarity or normalization imposed on a chart. -/
theorem fiber_isotropy_skew (N : FiberConnection P) (a b : P.T10 x) :
    fiberPair g x (N.cov x U a) b + fiberPair g x a (N.cov x U b) = 0 := by
  obtain ⟨c,hc⟩ := product_at P x
  have h := isotropy_real g U c hc hU hhol hz hk N a
  have d := h (Complex.I • b)
  rw [map_smul, fiberPair_smul_I, fiberPair_smul_I] at d
  rw [Complex.mul_re, Complex.mul_re, Complex.I_re, Complex.I_im] at d
  apply Complex.ext
  · exact h b
  · rw [Complex.add_im,Complex.zero_im]
    linarith only [d]

end NonlinearBKNMorphism.HarmonicMetric
