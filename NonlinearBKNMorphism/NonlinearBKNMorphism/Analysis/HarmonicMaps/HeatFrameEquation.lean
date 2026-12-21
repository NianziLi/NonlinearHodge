import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatExponentialFrames
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCompositionChange


noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [T2Space Y] {m : Y → Bil F}

variable {ι : Type*} [Fintype ι] (C : GeodesicallyComplete m)
  (g : X → Bil E) (f : X → Y) (p : X) (y : Y)

/-- Source term for the semilinear PDE in the pullback tangent frame.
The entire first-order contribution from the domain connection is
included here. -/
def frameReaction (c : E → ι → E) (x : E) (w : F) (A : E →L[ℝ] F) : F :=
  heatCorrection m (heatCoordinates C f p y) (metricChristoffel (metricInChart g p))
    (c x) x w A

/-- Heat equation on a single local representative of a section. -/
def frameEquation (c : E → ι → E) (v : E × ℝ → F) (x : E) (t : ℝ) : Prop :=
  HasDerivAt (fun s => v (x,s))
    ((∑ i, fderiv ℝ (fderiv ℝ (fun r => v (r,t))) x (c x i) (c x i)) +
      frameReaction C g f p y c x (v (x,t)) (fderiv ℝ (fun r => v (r,t)) x)) t

theorem frameReaction_smooth [FiniteDimensional ℝ E]
    (hn : NPC m) (hm : IsSmoothRiemannianMetric F m) (hg : IsSmoothRiemannianMetric E g)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    {c : E → ι → E} {x : E} (hx : x ∈ (chartAt E p).target)
    (hy : f ((chartAt E p).symm x) ∈ (chartAt F y).source)
    (hc : ∀ i, ContDiffAt ℝ ∞ (fun z => c z i) x) (w : F) (A : E →L[ℝ] F) :
    ContDiffAt ℝ ∞ (fun z : E × F × (E →L[ℝ] F) =>
      frameReaction C g f p y c z.1 z.2.1 z.2.2) (x,w,A) := by
  let U := (chartAt E p).target ∩ (f ∘ (chartAt E p).symm) ⁻¹' (chartAt F y).source
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    exact inter_mem ((chartAt E p).open_target.mem_nhds hr.1)
      ((hf.continuous.continuousAt.comp ((chartAt E p).continuousAt_symm hr.1))
        ((chartAt F y).open_source.mem_nhds hr.2))
  have hr := (chartAt E p).map_target hx
  have hΓ := contDiffAt_metricChristoffel (metricInChart_smooth hg p _ hr)
    (metricInChart_isInvertible g hg.2.1 hr)
  rw [(chartAt E p).right_inv hx] at hΓ
  exact heatCorrection_smooth (P := heatCoordinates C f p y) (c := c) w A hm ho
    (show x ∈ U from ⟨hx,hy⟩)
    (fun _ hr w => (heatCoordinates_regular C hn f hf p y hr.1 hr.2 w).1)
    (fun _ hr w => (heatCoordinates_regular C hn f hf p y hr.1 hr.2 w).2) hΓ hc

omit [FiniteDimensional ℝ F] in
private lemma vertical_deriv {P : E × F → F} {x : E} {w : F}
    (hp : ContDiffAt ℝ ∞ P (x,w)) (u : F) :
    fderiv ℝ (fun b => P (x,b)) w u = fderiv ℝ P (x,w) (0,u) := by
  have h := (hp.differentiableAt (by simp)).hasFDerivAt.comp w
    ((hasFDerivAt_const (𝕜:=ℝ) x w).prodMk (hasFDerivAt_id (𝕜:=ℝ) w))
  exact DFunLike.congr_fun h.fderiv u

/-- A smooth coefficient field v solves the semilinear system iff its
exponential reconstruction solves the map heat equation in any valid
target chart. In an orthonormal frame the sum on the right is the
metric trace of the covariant Hessian. -/
theorem heatFrameEquation_iff (hn : NPC m) (hm : IsSmoothRiemannianMetric F m)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (c : E → ι → E) {v : E × ℝ → F} {x : E} {t : ℝ}
    (hx : x ∈ (chartAt E p).target)
    (hy : f ((chartAt E p).symm x) ∈ (chartAt F y).source)
    (hv : ContDiffAt ℝ ∞ v (x,t)) (a : Y)
    (ha : heatCoordinates C f p y (x,v (x,t)) ∈ (chartAt F a).source) :
    frameEquation C g f p y c v x t ↔
    let u := fun z : E × ℝ => chartAt F a (heatCoordinates C f p y (z.1,v z))
    fderiv ℝ u (x,t) (0,1) = ∑ i, covHess
      (productChristoffel (metricChristoffel (metricInChart g p)))
      (metricChristoffel (metricInChart m a)) u (x,t) (c x i,0) (c x i,0) := by
  let P := heatCoordinates (E:=E) C f p y
  let w := v (x,t)
  let V := chartAt F a ∘ P
  let D := fderiv ℝ (fun u => V (x,u)) w
  have h := heatCoordinates_regular C hn f hf p y hx hy w
  have hi : D.IsInvertible := h.2 a ha
  have hV : ContDiffAt ℝ ∞ V (x,w) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffOn_chart.contMDiffAt ((chartAt F a).open_source.mem_nhds ha)).comp _ h.1)
  have hc := mem_chart_source F (P (x,w))
  unfold frameEquation frameReaction heatCorrection
  rw [chartCorrection_eq _ _ _ hm h.1 hc ha (h.2 _ hc) hi]
  apply composeCorrection_iff (P := V) (L := D.inverse) _ _ _ hV hv
  · intro u
    rw [← vertical_deriv hV u]
    exact hi.inverse_apply_eq.mpr rfl
  · intro u
    rw [← vertical_deriv hV (D.inverse u)]
    exact (hi.inverse_apply_eq.mp rfl).symm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
