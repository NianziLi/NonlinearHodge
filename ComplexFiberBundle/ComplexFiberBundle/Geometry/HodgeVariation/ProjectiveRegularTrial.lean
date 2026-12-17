import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveFamilyCharts
import ComplexFiberBundle.Geometry.HodgeVariation.RegularTrial

noncomputable section
open Filter Topology Set ChartedSpace IsManifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open SurfaceMarking DeRhamCharts DeRhamCharts.SliceCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open SurfaceMarking.MarkedClassification SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedGluing

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {f : Y → S}
  (A : SmoothProjectiveCurves f) {d : ℕ} (hd : ∀ t, A.baseDimension t = d)
  (hn : ∀ t, Nonempty (CurveFiber f t))

/-- Every projective chart gives a regular family of disks after restricting
to its center fiber. -/
theorem regularTrial (s : S) :
    let _ := baseCharts A hd
    let _ := totalCharts A hd
    let _ := charts A hn
    RegularTrial (Base d) (Base d × ℂ) f s := by
  intro hS hY hX
  let P := A.localChart s
  refine ⟨Base (A.baseDimension s), inferInstance, inferInstance, inferInstance,
    P.e, P.mem, P.center, ?_, ↥P.charts, V A s, relative A hn s,
    open_V A s, cover_V A s, rfl, rfl, ?_⟩
  · filter_upwards [P.e.open_source.mem_nhds P.mem] with t ht
    exact base_contMDiffAt A hd s ht
  · intro i x hx
    let e := total P i.val A.continuous
    constructor
    · filter_upwards [e.open_source.mem_nhds (show x.val ∈ e.source from hx)] with y hy
      exact total_contMDiffAt A hd s i hy
    · filter_upwards [e.open_target.mem_nhds (e.map_source (show x.val ∈ e.source from hx))] with z hz
      exact total_symm_contMDiffAt A hd s i hz

variable {R : Type*} [TopologicalSpace R] [ChartedSpace SurfaceMarking.Plane R]
  (o : SurfaceOrientation R) (m : ∀ b, R ≃ₜ CurveFiber f b)

/-- An oriented smooth trivialization in the projective family atlases
gives a regular marking, including the two compatibility statements for
fiber holomorphy. -/
def regularMark :
    let _ := baseCharts A hd
    let _ := totalCharts A hd
    let _ := charts A hn
    (∀ b, DirectMark o (m b)) →
    ContMDiff ((𝓘(ℝ,Base d)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,Base d × ℂ) ∞
      (fun z : S × R => (m z.1 z.2).val) →
    (ρ : Y → R) → (∀ b s, ρ (m b s).val = s) →
    ContMDiff 𝓘(ℝ,Base d × ℂ) 𝓘(ℝ,SurfaceMarking.Plane) ∞ ρ →
    RegularMark (Base d) (Base d × ℂ) o m := by
  intro hS hY hX direct smooth ρ inverse inverseSmooth
  exact ⟨direct,smooth,ρ,inverse,inverseSmooth,fiber_inclusion A hd hn,fiber_restrict A hd hn⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
end
