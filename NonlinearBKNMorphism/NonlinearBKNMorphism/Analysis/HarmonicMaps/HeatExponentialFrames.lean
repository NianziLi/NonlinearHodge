import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatIsometryAction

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

/-- Coordinates in the fixed chart at y for the varying vector in T_q Y. -/
def expInFrame (C : GeodesicallyComplete m) (y q : Y) (w : F) : Y :=
  C.exp q (tangentCoordChange 𝓘(ℝ,F) y q q w)

/-- The exponential parametrization of maps near a reference map f.
The base patch is centered at p and the target frame comes from y. -/
def heatCoordinates (C : GeodesicallyComplete m) (f : X → Y) (p : X) (y : Y)
    (z : E × F) : Y :=
  expInFrame C y (f ((chartAt E p).symm z.1)) z.2

omit [FiniteDimensional ℝ F] [T2Space Y] in
lemma frame_cancel {a b q : Y} (ha : q ∈ (chartAt F a).source)
    (hb : q ∈ (chartAt F b).source) (v : F) :
    tangentCoordChange 𝓘(ℝ,F) b a q (tangentCoordChange 𝓘(ℝ,F) a b q v) = v := by
  have ha' : q ∈ (extChartAt 𝓘(ℝ,F) a).source := by rwa [extChartAt_source]
  have hb' : q ∈ (extChartAt 𝓘(ℝ,F) b).source := by rwa [extChartAt_source]
  rw [tangentCoordChange_comp ⟨⟨ha',hb'⟩,ha'⟩,tangentCoordChange_self ha']

variable (C : GeodesicallyComplete m) (hn : NPC m)

include hn in
lemma expInFrame_zero (y q : Y) : expInFrame C y q 0 = q := by
  rw [expInFrame,map_zero,C.exp_zero hn]

omit [FiniteDimensional ℝ F] [T2Space Y] in
private lemma inFrame_source {y q : Y} (hy : q ∈ (chartAt F y).source) (w : F) :
    let e := extChartAt 𝓘(ℝ,F).tangent (init (E:=F) y 0)
    (chartAt F y q,w) ∈ e.target ∧
      e.symm (chartAt F y q,w) = init q (tangentCoordChange 𝓘(ℝ,F) y q q w) := by
  let e := extChartAt 𝓘(ℝ,F).tangent (init (E:=F) y 0)
  let z := init q (tangentCoordChange 𝓘(ℝ,F) y q q w)
  have hs : z ∈ e.source := (state_source _ _).mpr hy
  have he : e z = (chartAt F y q,w) := by
    change (chartAt F y q,tangentCoordChange 𝓘(ℝ,F) q y q
      (tangentCoordChange 𝓘(ℝ,F) y q q w)) = _
    rw [frame_cancel hy (mem_chart_source F q)]
  change (chartAt F y q,w) ∈ e.target ∧ e.symm (chartAt F y q,w) = z
  rw [← he]
  exact ⟨e.map_source hs,e.left_inv hs⟩

include hn in
lemma expInFrame_smooth {a : E → Y} {w : E → F} {x : E} {y : Y}
    (ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ a x) (hw : ContDiffAt ℝ ∞ w x)
    (hy : a x ∈ (chartAt F y).source) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (fun z => expInFrame C y (a z) (w z)) x := by
  let e := extChartAt 𝓘(ℝ,F).tangent (init (E:=F) y 0)
  let g := fun z => (chartAt F y (a z),w z)
  have ht : g x ∈ e.target := (inFrame_source hy (w x)).1
  have hi : ContMDiffAt 𝓘(ℝ,F × F) 𝓘(ℝ,F).tangent ∞ e.symm (g x) :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds ht)
  have hc : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y) (a x) :=
    contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds hy)
  have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F × F) ∞ g x :=
    contMDiffAt_iff_contDiffAt.mpr
      ((contMDiffAt_iff_contDiffAt.mp (hc.comp x ha)).prodMk hw)
  apply ((C.smooth_endpoint hn _).comp x (hi.comp x hg)).congr_of_eventuallyEq
  filter_upwards [ha.continuousAt ((chartAt F y).open_source.mem_nhds hy)] with z hz
  change expInFrame C y (a z) (w z) = C.endpoint (e.symm (chartAt F y (a z),w z))
  rw [show e.symm (chartAt F y (a z),w z) = _ from (inFrame_source
    (show a z ∈ (chartAt F y).source from hz) (w z)).2]
  rfl

include hn in
lemma expInFrame_invertible {q y : Y} (hy : q ∈ (chartAt F y).source)
    (w : F) {a : Y} (ha : expInFrame C y q w ∈ (chartAt F a).source) :
    (fderiv ℝ (fun v => chartAt F a (expInFrame C y q v)) w).IsInvertible := by
  let L := tangentCoordChange 𝓘(ℝ,F) y q q
  let d := fderiv ℝ (chartAt F a ∘ C.exp q) (L w)
  have hp := ((C.exp_coord_smooth hn q (x:=L w) ha).differentiableAt
    (by simp)).hasFDerivAt.comp w L.hasFDerivAt
  change (fderiv ℝ ((chartAt F a ∘ C.exp q) ∘ L) w).IsInvertible
  rw [hp.fderiv]
  let D := d.comp L
  have hker : D.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have he : L v = 0 := C.exp_kernel hn q (x:=L w) ha (L v) hv
    calc
      v = tangentCoordChange 𝓘(ℝ,F) q y q (L v) :=
        (frame_cancel hy (mem_chart_source F q) v).symm
      _ = 0 := by rw [he,map_zero]
  have hran : D.toLinearMap.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
  exact ⟨ContinuousLinearEquiv.ofBijective D hker hran,rfl⟩

section
variable [SimplyConnectedSpace Y]

/-- Inverse coordinates in the pullback tangent frame. -/
def logInFrame (y q r : Y) : F :=
  tangentCoordChange 𝓘(ℝ,F) q y q (C.log hn q r)

lemma expInFrame_logInFrame {y q : Y} (hy : q ∈ (chartAt F y).source) (r : Y) :
    expInFrame C y q (logInFrame C hn y q r) = r := by
  rw [expInFrame,logInFrame,frame_cancel (mem_chart_source F q) hy,C.exp_log]

lemma logInFrame_expInFrame {y q : Y} (hy : q ∈ (chartAt F y).source) (w : F) :
    logInFrame C hn y q (expInFrame C y q w) = w := by
  rw [logInFrame,expInFrame,C.log_exp,frame_cancel hy (mem_chart_source F q)]

lemma logInFrame_smooth {a b : E → Y} {x : E} {y : Y}
    (ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ a x)
    (hb : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ b x)
    (hy : a x ∈ (chartAt F y).source) :
    ContDiffAt ℝ ∞ (fun z => logInFrame C hn y (a z) (b z)) x := by
  let e := extChartAt 𝓘(ℝ,F).tangent (init (E:=F) y 0)
  let g := fun z => C.logLift hn (b z,a z)
  have hs : g x ∈ e.source := (state_source _ _).mpr hy
  have he : ContMDiffAt 𝓘(ℝ,F).tangent 𝓘(ℝ,F × F) ∞ e (g x) :=
    contMDiffOn_extChartAt.contMDiffAt (by
      apply (chartAt _ _).open_source.mem_nhds
      unfold e at hs
      rwa [extChartAt_source] at hs)
  have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F).tangent ∞ g x :=
    ((C.smooth_logLift hn) _).comp x (hb.prodMk ha)
  exact contDiffAt_snd.comp x (contMDiffAt_iff_contDiffAt.mp (he.comp x hg))
end

include hn in
theorem heatCoordinates_regular (f : X → Y) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (p : X) (y : Y) {x : E} (hx : x ∈ (chartAt E p).target)
    (hy : f ((chartAt E p).symm x) ∈ (chartAt F y).source) (w : F) :
    ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,F) ∞ (heatCoordinates C f p y) (x,w) ∧
    ∀ a : Y, heatCoordinates C f p y (x,w) ∈ (chartAt F a).source →
      (fderiv ℝ (fun v => chartAt F a (heatCoordinates C f p y (x,v))) w).IsInvertible := by
  have hp : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm x :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E p).open_target.mem_nhds hx)
  have hfst : ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,E) ∞ Prod.fst (x,w) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hh : ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,F) ∞ (fun z => f ((chartAt E p).symm z.1)) (x,w) :=
    (hf _).comp (x,w) (hp.comp (x,w) hfst)
  exact ⟨expInFrame_smooth C hn hh contDiffAt_snd hy,
    fun _ ha => expInFrame_invertible C hn hy w ha⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
