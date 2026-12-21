import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneDefect
import NonlinearBKNMorphism.Geometry.Correspondence.PotentialDisks

/-!
# Local Dolbeault potentials for the hyperplane defect

A single nonvanishing denominator on a small neighborhood gives a smooth
primitive throughout that neighborhood. This also supplies the coordinate
regularity of the defect required in the scalar estimates.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
attribute [local instance] projRealModel projRealTower underlying

open Coupling.Global Subfibrations Bochner

open Vanishing.Scalar

variable {I : Type} [Fintype I] {K : KahlerBase.{u}}
    {L : ReductiveOfKahlerType K} {c : Coordinates L.Y I}
    {ρ : L.Y.carrier → ℝ} {Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier}

local notation "E" => L.Y.model

open NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

namespace HyperplaneCurvature

variable (m : HyperplaneCurvature L c ρ Ω) (v : L.G.Lie)

include m in
theorem defect_local_primitive : HasPotentials (Y := L.Y) (defect L v Ω) := by
  intro p z hz
  let e := chartAt E p
  obtain ⟨U,hu⟩ := exists_denominator c (e.symm z)
  refine ⟨defectPotential L c ρ v U p,?_⟩
  filter_upwards [e.open_target.eventually_mem hz,
    (e.symm.continuousAt hz).eventually ((c.open_nonzero U).eventually_mem hu)] with w hw hw'
  exact ⟨m.potential_smooth v U p w hw hw',m.defect_local v U p w hw hw'⟩

include m in
theorem defect_smooth (p : L.Y.carrier) (z : E) (hz : z ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (inParameter (Y := L.Y) (defect L v Ω) (chartAt E p).symm) z := by
  obtain ⟨φ,hφ⟩ := m.defect_local_primitive v p z hz
  have h := hφ.self_of_nhds.1.fderiv_right (m := ∞) (by simp)
  exact (barPartCLM.contDiff.contDiffAt.comp z h).congr_of_eventuallyEq
    (hφ.mono fun w hw => hw.2.symm)

include m in
theorem defect_continuous : ChartContinuous (Y := L.Y) (defect L v Ω) :=
  fun p z hz => (m.defect_smooth v p z hz).continuousAt.continuousWithinAt

end HyperplaneCurvature

end NonlinearBKNMorphism.ProjectiveMonodromy
