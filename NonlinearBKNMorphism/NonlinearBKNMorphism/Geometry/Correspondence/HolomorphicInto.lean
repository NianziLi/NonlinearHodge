import NonlinearBKNMorphism.Geometry.Graphs.AdaptedComplex
import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph

/-!
# Holomorphic sections in a realizing atlas

The complex charted space on the total space need not use the real
model of the original bundle. The differential in the new charts is
the real differential followed by the chart derivative.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Graphs.ComplexCoordinates

set_option maxHeartbeats 800000

variable {B D E S X : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace X] [ChartedSpace D X]
  [TopologicalSpace S] [ChartedSpace B S]
  {J : X → D →ₗ[ℝ] D}

/-- The Cauchy–Riemann test from a complex manifold to the new
complex atlas is intrinsic to the almost complex structure. -/
theorem Cover.holomorphic_into_iff (C : Cover J E)
    {f : S → X} (hf : MDifferentiable 𝓘(ℝ,B) 𝓘(ℝ,D) f) :
    (letI := C.charts
     MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,E) f) ↔
      ∀ s v, realD B D f s (Complex.I • v) = J (f s) (realD B D f s v) := by
  apply forall_congr'
  intro s
  let c := C.atPoint (f s)
  have hx : f s ∈ c.e.source := C.mem _
  let g := c.e ∘ f
  have dc := (c.forward (f s) hx).mdifferentiableAt one_ne_zero
  have dg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g s := dc.comp s (hf s)
  let w : B → E := g ∘ (chartAt B s).symm
  let p := chartAt B s s
  have hw : DifferentiableWithinAt ℝ w (Set.range (id : B → B)) p :=
    dg.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id,differentiableWithinAt_univ] at hw
  have eq : fderiv ℝ w p = (realD D E c.e (f s)).comp (realD B D f s) := by
    rw [← realD_comp (f := f) (g := c.e) s dc (hf s)]
    change fderiv ℝ w p = realD B E g s
    unfold realD mfderiv
    rw [ite_eq_left dg]
    change fderiv ℝ w p = fderivWithin ℝ w (Set.range (id : B → B)) p
    rw [Set.range_id,fderivWithin_univ]
  let _ := C.charts
  constructor
  · intro h v
    have hwc : DifferentiableWithinAt ℂ w (Set.range (id : B → B)) p :=
      h.differentiableWithinAt_writtenInExtChartAt
    rw [Set.range_id,differentiableWithinAt_univ] at hwc
    have he := eq.symm.trans (hwc.hasFDerivAt.restrictScalars ℝ).fderiv
    apply (c.left hx).injective
    rw [c.cr _ hx]
    let T := (realD D E c.e (f s)).comp (realD B D f s)
    change T (Complex.I • v) = Complex.I • T v
    unfold T
    rw [he]
    exact map_smul (fderiv ℂ w p) Complex.I v
  · intro h
    refine mdifferentiableAt_of_complex_realChartDerivative (hf s).continuousAt ?_ ?_
    · exact hw
    intro v
    change fderiv ℝ w p (Complex.I • v) = Complex.I • fderiv ℝ w p v
    rw [eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h,c.cr _ hx]

end NonlinearBKNMorphism.Graphs.ComplexCoordinates
