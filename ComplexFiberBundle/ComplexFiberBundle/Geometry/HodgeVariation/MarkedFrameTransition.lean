import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTransition
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedFiberLeviChange

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e} {s t : S}
    {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : W → W →L[ℝ] W} {J : V → V →L[ℝ] V}

abbrev fiberPlots (L : ComplexLieChart e) (A : SmoothProjectiveCurves f) (s : S) :
    Plots (FiberSpace L (curveCoordinates A) s) :=
  inducedPlots (ChartPlot (Classifying L (curveCoordinates A))) (fun t => t.val.val)

/-- Real coordinates of a centered holomorphic chart of the marked
de Rham fiber. Encoding may be nonlinear, so the complex structure I
can vary in the real coordinates. -/
structure FiberFrame (L : ComplexLieChart e) (A : SmoothProjectiveCurves f) (s : S)
    (I : W → W →L[ℝ] W) where
  chart : GeometricChart (fiberPlots L A s)
  plot : fiberPlots L A s chart.D chart.c
  enter : W → chart.D.Pts
  leave : Coord chart.D.dim → W
  left : ∀ᶠ w in 𝓝 0, leave (enter w).val = w
  right : ∀ᶠ z in 𝓝 (enter 0).val, (enter (leave z)).val = z
  enter_smooth : ContDiffAt ℝ 2 (fun w => (enter w).val) 0
  leave_smooth : ContDiffAt ℝ 2 leave (enter 0).val
  enter_I : ∀ᶠ w in 𝓝 0, ∀ v,
    fderiv ℝ (fun u => (enter u).val) w (I w v) =
      Complex.I • fderiv ℝ (fun u => (enter u).val) w v
  leave_I : ∀ᶠ z in 𝓝 (enter 0).val, ∀ v,
    fderiv ℝ leave z (Complex.I • v) = I (leave z) (fderiv ℝ leave z v)

namespace FiberFrame
variable (B : FiberFrame L A s I) (C : FiberFrame L A t J)

def point (w : W) := B.chart.c (B.enter w)

theorem locally_injective : ∃ U ∈ 𝓝 (0 : W), Set.InjOn B.point U := by
  refine ⟨_,B.left,?_⟩
  intro u hu v hv eq
  exact hu.symm.trans ((congrArg (fun p : B.chart.D.Pts => B.leave p.val)
    (B.chart.inj eq)).trans hv)

/-- Holomorphic coordinates of the actual change of marking on an
open parameter chart. No differentiability of the transition is an
input. -/
theorem chart_transition (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    (a : ↥(N.domain ∩ M.domain))
    (h0 : fiberChange N M L a (B.point 0) = C.point 0) :
    ∃ g : Coord B.chart.D.dim → Coord C.chart.D.dim,
      g (B.enter 0).val = (C.enter 0).val ∧
      AnalyticAt ℂ g (B.enter 0).val ∧
      ∀ᶠ w in 𝓝 (B.enter 0).val, ∃ (p : B.chart.D.Pts) (b : C.chart.D.Pts),
        p.val = w ∧ b.val = g w ∧ C.chart.c b = fiberChange N M L a (B.chart.c p) := by
  let q := fun p => fiberChange N M L a (B.chart.c p)
  have hq : fiberPlots L A t B.chart.D q :=
    fiberChange_hol N M L a B.chart.D B.chart.c B.plot
  have stable : ParamStable (fiberPlots L A t) := by
    intro P Q q k h hk
    exact ChartPlot.precomp (r := Classifying L (curveCoordinates A))
      (q := fun p => (q p).val.val) h hk
  have hs : Saturated (fiberPlots L A t) B.chart.D q := by
    intro Q k hk F _ _ _ u hu
    exact hu Q id (ParamHol.ident Q) _ (stable _ _ _ k hq hk)
  have hW := saturated_preimage_open C.chart.open_range hs
  let Z := q ⁻¹' range C.chart.c
  let D := paramPart B.chart.D Z hW
  let u : D.Pts := ⟨(B.enter 0).val,B.enter 0,⟨C.enter 0,h0.symm⟩,rfl⟩
  have hD : IsOpen D.region := B.chart.openD.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  obtain ⟨l,hl,he⟩ := C.chart.inverse_on_plot stable hs
  obtain ⟨g,hg,eg⟩ := hl.2 u
  have hx : l u = C.enter 0 := C.chart.inj ((he u).trans h0)
  refine ⟨g,eg.self_of_nhds.trans (congrArg Subtype.val hx),?_,?_⟩
  · obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp hg
    exact NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
      ho (show DifferentiableOn ℂ g U from fun z hz => (hU hz).differentiableWithinAt) u.val hm
  · have hh := hD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds eg
    filter_upwards [hh] with w hw
    obtain ⟨z,hz,rfl⟩ := hw
    exact ⟨pin _ _ hW z,l z,rfl,hz.symm,he z⟩

end FiberFrame
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end