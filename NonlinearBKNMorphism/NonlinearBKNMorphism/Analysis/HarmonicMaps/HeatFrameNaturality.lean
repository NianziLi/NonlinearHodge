import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatExponentialFrames
import NonlinearBKNMorphism.Analysis.HarmonicMaps.IsometricExponential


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

/-- An isometric action on the model target, given pointwise in chart
coordinates. The acting index need not carry a smooth structure. -/
structure HeatIsometry (m : Y → Bil F) (L : Y → Y) : Prop where
  smooth : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L
  metric : ∀ q : Y, ∀ v w : F, m (L q) (chartDifferential F F L q v)
    (chartDifferential F F L q w) = m q v w

/-- Differential of the fibre action from the fixed frame at y to
the fixed frame at y', at the reference value q. -/
def frameTransition (L : Y → Y) (y y' q : Y) : F →L[ℝ] F :=
  fderiv ℝ (mapCoords F L y y') (chartAt F y q)

variable {L : Y → Y} {q y y' : Y}

omit [FiniteDimensional ℝ F] [T2Space Y] in
lemma frameTransition_smooth {a : E → Y} {x : E}
    (hl : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ a x)
    (hy : a x ∈ (chartAt F y).source) (hy' : L (a x) ∈ (chartAt F y').source) :
    ContDiffAt ℝ ∞ (fun z => frameTransition (F:=F) L y y' (a z)) x := by
  let z := chartAt F y (a x)
  have h1 : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y).symm z :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt F y).open_target.mem_nhds ((chartAt F y).map_source hy))
  have h2 : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y') (L ((chartAt F y).symm z)) := by
    unfold z
    rw [(chartAt F y).left_inv hy]
    exact contMDiffOn_chart.contMDiffAt ((chartAt F y').open_source.mem_nhds hy')
  have h : ContDiffAt ℝ ∞ (mapCoords F L y y') z :=
    contMDiffAt_iff_contDiffAt.mp (h2.comp z ((hl _).comp z h1))
  have hb : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y) (a x) :=
    contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds hy)
  exact (h.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp x
    (contMDiffAt_iff_contDiffAt.mp (hb.comp x ha))

omit [FiniteDimensional ℝ F] [T2Space Y] in
lemma frameTransition_differential (hl : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (hy : q ∈ (chartAt F y).source) (hy' : L q ∈ (chartAt F y').source) (w : F) :
    tangentCoordChange 𝓘(ℝ,F) y' (L q) (L q) (frameTransition L y y' q w) =
      chartDifferential F F L q (tangentCoordChange 𝓘(ℝ,F) y q q w) := by
  rw [frameTransition,deriv_mapCoords hl hy hy']
  simp only [ContinuousLinearMap.comp_apply,frame_cancel (mem_chart_source F (L q)) hy']

variable (C : GeodesicallyComplete m) (hn : NPC m)

include hn in
theorem expInFrame_natural (hi : HeatIsometry m L)
    (hy : q ∈ (chartAt F y).source) (hy' : L q ∈ (chartAt F y').source) (w : F) :
    expInFrame C y' (L q) (frameTransition L y y' q w) = L (expInFrame C y q w) := by
  rw [expInFrame,frameTransition_differential hi.smooth hy hy',C.exp_isometry hn hi.smooth hi.metric]
  rfl

variable [SimplyConnectedSpace Y]

include hn in
lemma expInFrame_injective (hy : q ∈ (chartAt F y).source) :
    Function.Injective (expInFrame C y q) := by
  intro v w h
  have he := (C.exp_bijective hn q).injective h
  exact (frame_cancel hy (mem_chart_source F q) v).symm.trans
    ((congrArg (tangentCoordChange 𝓘(ℝ,F) q y q) he).trans
      (frame_cancel hy (mem_chart_source F q) w))

lemma logInFrame_natural (hi : HeatIsometry m L)
    (hy : q ∈ (chartAt F y).source) (hy' : L q ∈ (chartAt F y').source) (r : Y) :
    logInFrame C hn y' (L q) (L r) = frameTransition L y y' q (logInFrame C hn y q r) := by
  apply expInFrame_injective C hn hy'
  rw [expInFrame_logInFrame C hn hy',expInFrame_natural C hn hi hy hy',
    expInFrame_logInFrame C hn hy]

include C hn in
lemma frameTransition_leftInverse {R : Y → Y} (hi : HeatIsometry m L)
    (hj : HeatIsometry m R) (hr : Function.LeftInverse R L)
    (hy : q ∈ (chartAt F y).source) (hy' : L q ∈ (chartAt F y').source) :
    Function.LeftInverse (frameTransition (F:=F) R y' y (L q))
      (frameTransition (F:=F) L y y' q) := by
  intro w
  apply expInFrame_injective C hn hy
  have hz : R (L q) ∈ (chartAt F y).source := by rwa [hr q]
  have h := expInFrame_natural C hn hj hy' hz (frameTransition L y y' q w)
  rwa [hr q,expInFrame_natural C hn hi hy hy',hr _] at h

include C hn in
lemma frameTransition_comp {R T : Y → Y} {y'' : Y} (hi : HeatIsometry m L)
    (hj : HeatIsometry m R) (hk : HeatIsometry m T) (he : ∀ a, R (L a) = T a)
    (hy : q ∈ (chartAt F y).source) (hy' : L q ∈ (chartAt F y').source)
    (hy'' : T q ∈ (chartAt F y'').source) (w : F) :
    frameTransition R y' y'' (L q) (frameTransition L y y' q w) =
      frameTransition T y y'' q w := by
  apply expInFrame_injective C hn hy''
  have hz : R (L q) ∈ (chartAt F y'').source := by rwa [he q]
  have h := expInFrame_natural C hn hj hy' hz (frameTransition L y y' q w)
  rw [he q,expInFrame_natural C hn hi hy hy',he _,← expInFrame_natural C hn hk hy hy''] at h
  exact h

include hn in
omit [TopologicalSpace X] in
/-- Equivariance of the reconstructed map is equivalent to linear
equivariance of its vector along f. -/
lemma exp_equivariant_iff {ι : Type*} (S : ι → X → X) (T : ι → Y → Y)
    (hi : ∀ a, HeatIsometry m (T a)) (f : X → Y) (hf : ∀ a x, f (S a x) = T a (f x))
    (v : X → F) :
    (∀ a x, C.exp (f (S a x)) (v (S a x)) = T a (C.exp (f x) (v x))) ↔
    ∀ a x, v (S a x) = chartDifferential F F (T a) (f x) (v x) := by
  constructor
  · intro h a x
    apply (C.exp_bijective hn (T a (f x))).injective
    rw [C.exp_isometry hn (hi a).smooth (hi a).metric]
    simpa only [hf a x] using h a x
  · intro h a x
    rw [h,hf,C.exp_isometry hn (hi a).smooth (hi a).metric]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
