import NonlinearBKNMorphism.Geometry.Correspondence.TangentOperators
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalCharts

/-!
# Holomorphic immersions on the fibers

The relative differential is calculated in product charts using only the
vertical complex structures. Both total spaces may be nonintegrable.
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

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (C : ProductChart P V) (T : ProductChart Q W)

def fiberMap (t : B) (z : V) : W := T.g (F.map (C.c.symm (t,z)))

variable {y : B × V}

theorem fiberMap_real (hy : y ∈ C.c.target) (ht : F.map (C.c.symm y) ∈ T.c.source) :
    DifferentiableAt ℝ (F.fiberMap C T y.1) y.2 ∧
    ∀ w : V, fderiv ℝ (F.fiberMap C T y.1) y.2 w =
      fiberComponentD B W T.g (F.map (C.c.symm y))
        (F.d (C.c.symm y) (C.back y w)) := by
  have dg := (T.fiberAt ht).mdifferentiableAt (by simp)
  have df := (F.smooth (C.c.symm y)).mdifferentiableAt (by simp)
  have dk := (C.invAt hy).mdifferentiableAt (by simp)
  have hr : DifferentiableAt ℝ ((T.g ∘ F.map) ∘ C.c.symm) y :=
    mdifferentiableAt_iff_differentiableAt.mp ((dg.comp _ df).comp y dk)
  have dj := (hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk (hasFDerivAt_id y.2)
  have e := mfderiv_comp y (dg.comp _ df) dk
  rw [mfderiv_eq_fderiv,mfderiv_comp _ dg df] at e
  refine ⟨(NzLean.DifferentialGeometry.Lemma232.compAtImage hr dj rfl).differentiableAt,fun w => ?_⟩
  have h : fderiv ℝ (F.fiberMap C T y.1) y.2 w =
      fderiv ℝ ((T.g ∘ F.map) ∘ C.c.symm) y (0,w) :=
    DFunLike.congr_fun (NzLean.DifferentialGeometry.Lemma232.compAtImage hr dj rfl).fderiv w
  rw [h]
  exact DFunLike.congr_fun e (0,w)

theorem fiberMap_complex (hf : F.FiberwiseHolomorphic)
    (hy : y ∈ C.c.target) (ht : F.map (C.c.symm y) ∈ T.c.source) :
    DifferentiableAt ℂ (F.fiberMap C T y.1) y.2 := by
  obtain ⟨hr,dv⟩ := F.fiberMap_real C T hy ht
  apply NonlinearHodge.PaperGeometry.LocalDolbeault.differentiableAt_of_dbar_eq_zero hr
  ext w
  change (2 : ℂ)⁻¹ • (fderiv ℝ (F.fiberMap C T y.1) y.2 w +
    Complex.I • fderiv ℝ (F.fiberMap C T y.1) y.2 (Complex.I • w)) = 0
  rw [dv,dv,C.back_complex hy,← F.dv_val,hf,T.cr _ ht,F.dv_val,
    smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]

theorem fiberMap_deriv (hf : F.FiberwiseHolomorphic)
    (hy : y ∈ C.c.target) (ht : F.map (C.c.symm y) ∈ T.c.source) (w : V) :
    fderiv ℂ (F.fiberMap C T y.1) y.2 w =
      fiberComponentD B W T.g (F.map (C.c.symm y))
        (F.d (C.c.symm y) (C.back y w)) := by
  have e := ((F.fiberMap_complex C T hf hy ht).hasFDerivAt.restrictScalars ℝ).fderiv
  exact (DFunLike.congr_fun e w).symm.trans ((F.fiberMap_real C T hy ht).2 w)

theorem fiberMap_injective (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic)
    (hy : y ∈ C.c.target) (ht : F.map (C.c.symm y) ∈ T.c.source) :
    Function.Injective (fderiv ℂ (F.fiberMap C T y.1) y.2) := by
  intro a b h
  rw [F.fiberMap_deriv C T hf hy ht,F.fiberMap_deriv C T hf hy ht] at h
  let L := fun w => (⟨C.back y w,C.back_vertical hy w⟩ : verticalSpace B V P.f (C.c.symm y))
  have e : F.dv _ (L a) = F.dv _ (L b) := T.fiber_injective ht h
  exact (C.back_fiber hy a).symm.trans
    ((congrArg (fun v : verticalSpace B V P.f (C.c.symm y) =>
      fiberComponentD B V C.g (C.c.symm y) v.val) (hi _ e)).trans (C.back_fiber hy b))

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
