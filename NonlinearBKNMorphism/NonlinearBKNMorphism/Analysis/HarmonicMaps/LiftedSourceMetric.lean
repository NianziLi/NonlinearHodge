import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GroupHarmonicMetric
import NonlinearBKNMorphism.Geometry.Coverings.HolomorphicCoverAtlas
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactRealFormMetricDescent

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.Definition515

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open CompactRealFormMetricDescent

universe u

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

variable {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}

section Sheets
variable (hπ : IsCoveringMap π)
local notation "sheets" => liftedChartedSpace (S := S) hπ.isLocalHomeomorph

theorem chart_eq :
    letI : ChartedSpace S.model D := sheets
    ∀ d y : D, chartAt S.model d y = chartAt S.model (π d) (π y) := by
  let : ChartedSpace S.model D := sheets
  intro d y
  let e := (hπ.isLocalHomeomorph d).choose
  have he : (e : D → S.carrier) = π := (hπ.isLocalHomeomorph d).choose_spec.2.symm
  change chartAt S.model (e d) (e y) = _
  rw [he]

theorem in_source :
    letI : ChartedSpace S.model D := sheets
    ∀ {d y : D}, y ∈ (chartAt S.model d).source →
      π y ∈ (chartAt S.model (π d)).source := by
  let : ChartedSpace S.model D := sheets
  intro d y hy
  let e := (hπ.isLocalHomeomorph d).choose
  have he : (e : D → S.carrier) = π := (hπ.isLocalHomeomorph d).choose_spec.2.symm
  rw [← he]
  exact hy.2

theorem chart_symm :
    letI : ChartedSpace S.model D := sheets
    ∀ (d : D) {z}, z ∈ (chartAt S.model d).target →
      π ((chartAt S.model d).symm z) = (chartAt S.model (π d)).symm z := by
  let : ChartedSpace S.model D := sheets
  intro d z hz
  have h := (chartAt S.model d).right_inv hz
  rw [chart_eq (S := S) hπ] at h
  exact ((chartAt S.model (π d)).left_inv
    (in_source (S := S) hπ ((chartAt S.model d).map_target hz))).symm.trans
      (congrArg (chartAt S.model (π d)).symm h)

variable [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

theorem realManifold :
    letI : ChartedSpace S.model D := sheets
    IsManifold 𝓘(ℝ,S.model) ∞ D := by
  let : ChartedSpace S.model D := sheets
  let : IsManifold 𝓘(ℂ,S.model) ⊤ D := liftedIsManifold (S := S) hπ.isLocalHomeomorph
  exact Submersion.underlyingRealManifold

omit [IsScalarTower ℝ ℂ S.model] in
/-- The differential of a lifted inverse chart coincides with the
differential of the base inverse chart in the preferred frames. -/
theorem chartD_sheet :
    letI : ChartedSpace S.model D := sheets
    ∀ (d : D) {z}, z ∈ (chartAt S.model d).target →
      chartD d z = chartD (π d) z := by
  let : ChartedSpace S.model D := sheets
  intro d z hz
  unfold chartD
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(chartAt S.model d).open_target.mem_nhds hz] with w hw
  unfold transition
  rw [chart_eq (S := S) hπ, chart_symm (S := S) hπ d hz, chart_symm (S := S) hπ d hw]

end Sheets

variable [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

theorem chartD_complex (p : S.carrier) {z : S.model} (hz : z ∈ (chartAt S.model p).target)
    (v : S.model) :
    chartD p z (Complex.I • v) = Complex.I • chartD p z v := by
  let x := (chartAt S.model p).symm z
  have he : MDifferentiableAt 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) (chartAt S.model p).symm z :=
    (mdifferentiable_chart p).mdifferentiableAt_symm hz
  have hx : MDifferentiableAt 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) (chartAt S.model x) x :=
    (mdifferentiable_chart x).mdifferentiableAt (mem_chart_source _ _)
  have h : DifferentiableAt ℂ (transition p x) z :=
    mdifferentiableAt_iff_differentiableAt.mp (hx.comp z he)
  change fderiv ℝ (transition p x) z (Complex.I • v) =
    Complex.I • fderiv ℝ (transition p x) z v
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (transition p x) z) Complex.I v

/-- Pullback of the base Riemannian tensor in the preferred covering charts. -/
def metric (π : D → S.carrier) (om : S.carrier → Bil S.model) (d : D) : Bil S.model :=
  let J := (Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ
  ((ContinuousLinearMap.compL ℝ S.model S.model ℝ).flip J).comp (om (π d))

omit [TopologicalSpace D] in
theorem metric_apply (om : S.carrier → Bil S.model) (d : D) (u v : S.model) :
    metric (S := S) π om d u v = om (π d) u (Complex.I • v) := rfl

theorem metric_smooth (hπ : IsCoveringMap π) {om : S.carrier → Bil S.model} (hom : IsKahler om) :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    IsSmoothRiemannianMetric S.model (metric (S := S) π om) := by
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  obtain ⟨_,hC,_,_,hs,hp⟩ := (kahler_metric_coordinates S om).mp hom
  refine ⟨fun d => hs (π d), fun d => hp (π d), ?_⟩
  intro d c u v
  have hz := (chartAt S.model (π d)).map_source (mem_chart_source _ _)
  have h : ContDiffAt ℝ ∞ (fun z => twoChart om (π d) z u (Complex.I • v))
      (chartAt S.model (π d) (π d)) :=
    ((hC _ _ hz).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  rw [← chart_eq (S := S) hπ d d] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)),
    (chartAt S.model (π d)).open_target.mem_nhds (show c d ∈ (chartAt S.model (π d)).target
      by rw [show c d = _ from chart_eq (S := S) hπ d d]; exact hz)] with z hzd hzs
  change om (π (c.symm z)) (chartD d z u) (Complex.I • chartD d z v) =
    om ((chartAt S.model (π d)).symm z) (chartD (π d) z u) (chartD (π d) z (Complex.I • v))
  rw [chartD_sheet (S := S) hπ d hzd, chartD_complex (S := S) (π d) hzs,
    show π (c.symm z) = _ from chart_symm (S := S) hπ d hzd]

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource

end
