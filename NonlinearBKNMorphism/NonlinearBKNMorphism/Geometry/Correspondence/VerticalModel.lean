import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothProductCoordinates
import NonlinearBKNMorphism.Geometry.Linearization.SmoothSplittings
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The vertical complex structure in a smooth product chart

The coordinate operator on the real fiber model is obtained by lifting
a constant vertical vector and applying the intrinsic vertical complex
structure. Its square and smoothness follow from the bundle axioms.
-/

noncomputable section

open Filter Set TopologicalSpace
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Linearization.Curved

namespace ComplexFiberBundle.Geometry.ComplexBundles.ProductPatch

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} (p : ProductPatch P)

local notation "I₀" => 𝓘(ℝ,B × V)

/-- The complex structure in the fiber coordinate of the chart. -/
def modelJ (z : B × V) : V →L[ℝ] V :=
  let y := p.c.symm z
  let T := (verticalSpace B V P.f y).subtype.comp ((P.J y).comp (p.vertLift y))
  ((LinearMap.snd ℝ B V).comp ((inChartD ℝ p.c y).comp T)).toContinuousLinearMap

theorem vertLift_coord {y : X} (hy : y ∈ p.c.source) (v : V) :
    mfderiv I₀ I₀ p.c y (p.vertLift y v).val = (0,v) := by
  have e : p.c ∘ p.c.symm =ᶠ[𝓝 (p.c y)] id := by
    filter_upwards [p.c.open_target.eventually_mem (p.c.map_source hy)] with t ht
    exact p.c.right_inv ht
  have h := e.mfderiv_eq (I := I₀) (I' := I₀)
  have d : MDifferentiableAt I₀ I₀ p.c (p.c.symm (p.c y)) := by
    rw [p.c.left_inv hy]
    exact (p.forward.contMDiffAt (p.c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have d' := (p.backward.contMDiffAt (p.c.open_target.mem_nhds (p.c.map_source hy)))
    |>.mdifferentiableAt (by simp)
  rw [mfderiv_comp _ d d',p.c.left_inv hy,mfderiv_id] at h
  rw [p.vertLift_val hy]
  exact DFunLike.congr_fun h (0,v)

/-- Applying the coordinate operator and then lifting agrees with
applying the original complex structure to the vertical lift. -/
theorem vertLift_modelJ {y : X} (hy : y ∈ p.c.source) (v : V) :
    p.vertLift y (p.modelJ (p.c y) v) = P.J y (p.vertLift y v) := by
  obtain ⟨w,hw⟩ := (p.vertLift_bijective hy).surjective (P.J y (p.vertLift y v))
  have h : p.modelJ (p.c y) v = w := by
    change (mfderiv I₀ I₀ p.c (p.c.symm (p.c y))
      (P.J _ (p.vertLift (p.c.symm (p.c y)) v)).val).2 = w
    rw [p.c.left_inv hy,← hw,p.vertLift_coord hy]
  rw [h,hw]

theorem modelJ_apply {y : X} (hy : y ∈ p.c.source) (v : V) :
    mfderiv I₀ I₀ p.c y (P.J y (p.vertLift y v)).val = (0,p.modelJ (p.c y) v) := by
  rw [← p.vertLift_modelJ hy,p.vertLift_coord hy]

theorem modelJ_square {z : B × V} (hz : z ∈ p.c.target) (v : V) :
    p.modelJ z (p.modelJ z v) = -v := by
  have hy := p.c.map_target hz
  have h (w : V) := p.vertLift_modelJ hy w
  simp only [p.c.right_inv hz] at h
  apply (p.vertLift_bijective hy).injective
  rw [h,h,P.square,map_neg]

theorem modelJ_smooth : ContDiffOn ℝ ∞ p.modelJ p.c.target := by
  apply contDiffOn_clm_apply.mpr
  intro v z hz
  have hy := p.c.map_target hz
  have h := P.smooth_J (fun q => p.vertLift q v) _ (p.smoothVert hy v)
  have d := tangent_eval (p.forward.contMDiffAt (p.c.open_source.mem_nhds hy)) h
  have d' := d.comp z (p.backward.contMDiffAt (p.c.open_target.mem_nhds hz))
  exact (contMDiffAt_iff_contDiffAt.mp d').snd.contDiffWithinAt

end ComplexFiberBundle.Geometry.ComplexBundles.ProductPatch
