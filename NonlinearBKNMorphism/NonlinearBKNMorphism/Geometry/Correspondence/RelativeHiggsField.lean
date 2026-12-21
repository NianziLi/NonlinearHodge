import NonlinearBKNMorphism.Geometry.Correspondence.FiberwiseDerivative
import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicAlong

/-!
# Relative holomorphicity of the induced Higgs field

The coefficients on each fiber are recovered from the derivative of
the fiber map. This uses only holomorphicity on the fibers and an
injective differential. No total Dolbeault equation enters.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs
open ComplexCoordinates

set_option maxHeartbeats 800000

universe u v v' w z z'
variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}
  {I : TotalJ P} {K : TotalJ Q}

open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization Linearization.Curved Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

namespace HiggsTensor

def onFiber (θ : HiggsTensor P) (C : ProductChart P V) (b t : B) (z : V) : V :=
  let x := C.c.symm (t,z)
  fiberComponentD B V C.g x (θ.theta x b).val

/-- Holomorphicity along every fiber in every adapted product chart. -/
def Relative (θ : HiggsTensor P) : Prop :=
  ∀ (C : ProductChart P V) (y : B × V), y ∈ C.c.target →
    ∀ b : B, DifferentiableAt ℂ (θ.onFiber C b y.1) y.2

theorem back_field (θ : HiggsTensor P) (C : ProductChart P V) {y : B × V}
    (hy : y ∈ C.c.target) (b : B) :
    C.back y (θ.onFiber C b y.1 y.2) = (θ.theta (C.c.symm y) b).val := by
  let w := θ.onFiber C b y.1 y.2
  let a : verticalSpace B V P.f (C.c.symm y) := ⟨C.back y w,C.back_vertical hy w⟩
  have e : a = θ.theta (C.c.symm y) b :=
    C.fiber_injective (C.c.map_target hy) (C.back_fiber hy w)
  exact congrArg Subtype.val e

end HiggsTensor

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (C : ProductChart P V) (T : ProductChart Q W)
  {θ : HiggsTensor P} {η : HiggsTensor Q}

theorem fiberMap_related (hf : F.FiberwiseHolomorphic) (h : F.IsHiggs I K θ η)
    {y : B × V} (hy : y ∈ C.c.target) (ht : F.map (C.c.symm y) ∈ T.c.source) (b : B) :
    fderiv ℂ (F.fiberMap C T y.1) y.2 (θ.onFiber C b y.1 y.2) =
      η.onFiber T b (T.d (C.d.symm y.1)) (F.fiberMap C T y.1 y.2) := by
  have he : T.c.symm (T.d (C.d.symm y.1),F.fiberMap C T y.1 y.2) =
      F.map (C.c.symm y) := by
    have e := T.decode ht
    rw [F.over_apply,C.projection hy] at e
    exact e
  rw [F.fiberMap_deriv C T hf hy ht,θ.back_field C hy,← F.dv_val,h.2]
  unfold HiggsTensor.onFiber
  rw [he]

theorem relative_higgs_of_immersion (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic)
    (h : F.IsHiggs I K θ η) (hη : η.Relative) : θ.Relative := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let _ : FiniteDimensional ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
  intro C y hy b
  obtain ⟨T,ht⟩ := product_at Q (F.map (C.c.symm y))
  have hn : Tendsto (fun z => (y.1,z)) (𝓝 y.2) (𝓝 y) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have hm : Tendsto (F.map ∘ C.c.symm) (𝓝 y) (𝓝 (F.map (C.c.symm y))) :=
    (F.smooth _).continuousAt.tendsto.comp (C.invAt hy).continuousAt.tendsto
  have he := hn.eventually ((C.c.open_target.eventually_mem hy).and
    (hm.eventually (T.c.open_source.eventually_mem ht)))
  refine Immersed.holomorphic_along (f := F.fiberMap C T y.1)
    (b := η.onFiber T b (T.d (C.d.symm y.1))) ?_
    (F.fiberMap_injective C T hi hf hy ht) ?_ ?_
  · exact he.mono fun z hz => F.fiberMap_complex C T hf (y := (y.1,z)) hz.1 hz.2
  · exact he.mono fun z hz => F.fiberMap_related C T hf h (y := (y.1,z)) hz.1 hz.2 b
  · have e := hη T _ (T.c.map_source ht) b
    rw [(T.over _ ht).2,F.over_apply,C.projection hy] at e
    exact e

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
