import NonlinearBKNMorphism.Geometry.Correspondence.FrameExistence

/-!
# Holomorphic sections of the hyperplane bundle

A section is recorded by evaluation on each chosen homogeneous lift.
Dividing by a nonvanishing linear functional expresses it in a local
holomorphic trivialization. No regularity of the initial lifts is needed.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice
open Filter Set
open scoped Manifold Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates

universe u
variable {Y : ComplexManifold.{u}} {I : Type} [Fintype I] (c : Coordinates Y I)

/-- Global holomorphic sections of the restriction of O(1). -/
def sections : Submodule ℂ (Y.carrier → ℂ) where
  carrier := {s | ∀ y, ∀ U : V I →L[ℂ] ℂ, U (c.lift y) ≠ 0 →
    MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,ℂ) (fun x => s x / U (c.lift x)) y}
  zero_mem' := by
    intro y U _
    simp only [Pi.zero_apply,zero_div]
    exact mdifferentiableAt_const
  add_mem' := by
    intro s t hs ht y U hu
    simp only [Pi.add_apply,add_div]
    exact (hs y U hu).add (ht y U hu)
  smul_mem' := by
    intro a s hs y U hu
    simp only [Pi.smul_apply,smul_eq_mul,mul_div_assoc]
    exact mdifferentiableAt_const.mul (hs y U hu)

theorem section_diff {s : Y.carrier → ℂ} (hs : s ∈ c.sections)
    (y : Y.carrier) (U : V I →L[ℂ] ℂ) (hu : U (c.lift y) ≠ 0) :
    MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,ℂ) (fun x => s x / U (c.lift x)) y :=
  hs y U hu

theorem normalized_diff (y : Y.carrier) (U : V I →L[ℂ] ℂ) (hu : U (c.lift y) ≠ 0) :
    MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,V I)
      (fun x => (U (c.lift x))⁻¹ • c.lift x) y := by
  let e := chartAt Y.model y
  have hy : y ∈ e.source := mem_chart_source _ _
  have hd : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,V I)
      (normalizedChartLift Y.model c.lift U y) (e y) :=
    mdifferentiableAt_iff_differentiableAt.mpr (c.analytic y U hu).differentiableAt
  apply (hd.comp y ((mdifferentiable_chart (I := 𝓘(ℂ,Y.model)) y).mdifferentiableAt hy)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hy] with x hx
  change _ = (U (c.lift (e.symm (e x))))⁻¹ • c.lift (e.symm (e x))
  rw [e.left_inv hx]

theorem linear_mem (A : V I →L[ℂ] ℂ) :
    (fun y => A (c.lift y)) ∈ c.sections := by
  intro y U hu
  have hd : MDifferentiable 𝓘(ℂ,V I) 𝓘(ℂ,ℂ) A :=
    mdifferentiable_iff_differentiable.mpr A.differentiable
  simpa only [Function.comp_def,map_smul,smul_eq_mul,div_eq_inv_mul] using
    (hd _).comp y (c.normalized_diff y U hu)

theorem coordinate_mem (i : I) : (fun y => c.lift y i) ∈ c.sections := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)
  exact c.linear_mem ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)

end NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates
