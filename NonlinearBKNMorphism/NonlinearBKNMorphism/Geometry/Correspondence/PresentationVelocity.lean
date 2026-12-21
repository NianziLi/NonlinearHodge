import NonlinearBKNMorphism.Geometry.Correspondence.PresentationOrbit
import NonlinearBKNMorphism.Geometry.Correspondence.PresentationGauge
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactFormComparison

/-!
# The compact Lie algebra in the analytic presentation

A velocity from the exponential atlas gives a smooth curve through
the identity of the analytic group. Every point of the curve fixes
the same Kähler tensor. We evaluate the derivative in the unit chart
used in the harmonic map theorem.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{0}} (L : ReductiveOfKahlerType K)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000


namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)

attribute [local instance] cosetAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)


open PrincipalEquations GeometricData Axes
open NzLean.NonlinearHarmonicMetrics Definition515
variable (p : L.G.AnalyticPresentation)

local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => ComplexManifold.model (ReductiveGroup.AnalyticPresentation.G p)
local notation "H" => ComplexManifold.carrier (ReductiveGroup.AnalyticPresentation.G p)


open ChartedSpace

theorem forward_velocity (v : m.algebra) :
    subgroupVelocity p.G (m.presentedGroup p)
      (p.differential (D m.algebra E m.group.subtype 1 v)) := by
  let i := chartAt m.algebra (1 : m.group)
  let e := chartAt A (1 : H)
  let j : m.group → H := p.e ∘ m.group.subtype
  have hj : ContMDiff 𝓘(ℝ,m.algebra) 𝓘(ℝ,A) ∞ j := p.forward_smooth.comp m.inclusion
  have ej : j 1 = 1 := map_one p.e
  have hd : D m.algebra A j 1 v =
      p.differential (D m.algebra E m.group.subtype 1 v) := by
    have he := mfderiv_comp (1 : m.group) (p.forward_smooth.mdifferentiable (by simp) _)
      (m.inclusion.mdifferentiable (by simp) _)
    exact (DFunLike.congr_fun he v).trans (p.forward_real 1 _)
  rw [← hd]
  have hx : (1 : m.group) ∈ i.source := mem_chart_source _ _
  obtain ⟨a,h0,ha,hc,hv⟩ := CompactFormComparison.shortCurve
    (i.open_target.mem_nhds (i.map_source hx)) v
  refine ⟨j ∘ i.symm ∘ a,?_,fun t => (m.mem_forward p _).mpr (i.symm (a t)).property,?_,?_⟩
  · rw [Function.comp_apply,Function.comp_apply,h0,i.left_inv hx,ej]
  · have hsym : ContMDiffOn 𝓘(ℝ,m.algebra) 𝓘(ℝ,m.algebra) ∞ i.symm i.target :=
      contMDiffOn_chart_symm
    have ca : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,m.algebra) ∞ a := contMDiff_iff_contDiff.mpr hc
    exact hj.comp (fun t => (hsym.contMDiffAt (i.open_target.mem_nhds (ha t))).comp t (ca t))
  have he : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) e (j 1) := by
    rw [ej]
    exact (mdifferentiable_chart _).mdifferentiableAt (mem_chart_source _ _)
  have hjd := hj.mdifferentiable (by simp) 1
  have hw : MDifferentiableAt 𝓘(ℝ,m.algebra) 𝓘(ℝ,m.algebra) i.symm (a 0) := by
    rw [h0]
    exact (mdifferentiable_chart _).symm.mdifferentiableAt (i.map_source hx)
  have ht : DifferentiableAt ℝ ((e ∘ j) ∘ i.symm) (a 0) := by
    apply MDifferentiableAt.differentiableAt
    refine MDifferentiableAt.comp (g := e ∘ j) _ ?_ hw
    rw [h0,i.left_inv hx]
    exact he.comp 1 hjd
  have hv' := ht.hasFDerivAt.comp_hasDerivAt 0 hv
  rw [h0,coord_deriv (he.comp 1 hjd),mfderiv_comp 1 he hjd] at hv'
  change HasDerivAt _ (D A A e (j 1) (D m.algebra A j 1 v)) 0 at hv'
  have ec (w : A) : D A A e 1 w = w := chart_self (1 : H) w
  rw [ej,ec] at hv'
  exact hv'

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
