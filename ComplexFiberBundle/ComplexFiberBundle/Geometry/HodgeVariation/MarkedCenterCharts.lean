import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCenterLimit
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterTransition
import ComplexFiberBundle.Geometry.HodgeVariation.MoveCurveFrames
import ComplexFiberBundle.Geometry.HodgeVariation.StandardRealCharts

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates
open SurfaceMarking SurfaceMarking.MarkedSeparation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v

section Charts
variable {S : Type v} [TopologicalSpace S] {B κ α : Type*} [TopologicalSpace B]
  {D : Charts S (Fin 2 → ℝ) κ} {N : ComplexBase B}
  {c : B → α → OpenPartialHomeomorph S ℂ} (h : MarkedCoordinates N D c)

/-- The complex charted space at a parameter, on the fixed marked surface. -/
abbrev fiberCharts (b : B) : ChartedSpace ℂ S where
  atlas := Set.range (c b)
  chartAt x := c b (h.hol.1 b x).choose
  mem_chart_source x := (h.hol.1 b x).choose_spec
  chart_mem_atlas _ := ⟨_,rfl⟩

include h in
theorem transition_analytic (b : B) (i j : α) (x : S)
    (hi : x ∈ (c b i).source) (hj : x ∈ (c b j).source) :
    AnalyticAt ℂ ((c b j) ∘ (c b i).symm) (c b i x) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hm : (b,c b i x) ∈ {p : B × ℂ | p.2 ∈ (c p.1 i).target ∧
      (c p.1 i).symm p.2 ∈ (c p.1 j).source} :=
    ⟨(c b i).map_source hi, by simpa only [(c b i).left_inv hi]⟩
  have hk : ContinuousAt (fun z : ℂ => (b,z)) (c b i x) := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hk.eventually ((h.hol.2.2.1 i j).eventually_mem hm)] with z hz
  exact (Marked.Rechart.self_along (X := fun _ : B => S) h.hol).fixed b i j z hz.1 hz.2

def markedCurve (b : B) : MarkedPoints.Curve.{v,v} S where
  X := S
  charts := h.fiberCharts b
  mark := Homeomorph.refl S
  atlas := by
    intro y z x hi hj
    exact h.transition_analytic b (h.hol.1 b y).choose (h.hol.1 b z).choose x hi hj

theorem adapted (b : B) (i : α) (x : S) (hx : x ∈ (c b i).source) :
    letI := h.fiberCharts b
    MarkedSeparation.Adapted (c b i) x :=
  ⟨hx,h.transition_analytic b i (h.hol.1 b x).choose x hx (h.hol.1 b x).choose_spec,
    h.transition_analytic b (h.hol.1 b x).choose i x (h.hol.1 b x).choose_spec hx⟩

include h in
theorem inverse_cont (b : B) (i : α) (z : ℂ) (hz : z ∈ (c b i).target) :
    ContinuousAt (fun q : B × ℂ => (c q.1 i).symm q.2) (b,z) := by
  have hk : ContinuousAt (fun q : B × ℂ => (N.c b q.1,q.2)) (b,z) :=
    (((N.c b).continuousAt (N.mem b)).comp continuousAt_fst).prodMk continuousAt_snd
  apply ((h.inverse b i z hz).1.comp (f := fun q : B × ℂ => (N.c b q.1,q.2)) hk).congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst (p := (b,z))).eventually
    ((N.c b).open_source.eventually_mem (N.mem b))] with q hq
  simp only [Function.comp_apply,(N.c b).left_inv hq]

theorem moving : MovingCharts h.markedCurve := by
  intro b x
  obtain ⟨i,hi⟩ := h.hol.1 b x
  refine ⟨fun t => c t i,?_,?_⟩
  · filter_upwards [(h.op i).mem_nhds (x := (b,x)) hi] with q hq
    exact ⟨h.adapted q.1 i q.2 hq,h.cont i q hq⟩
  · filter_upwards [(h.hol.2.1 i).mem_nhds (x := (b,c b i x)) ((c b i).map_source hi)] with q hq
    exact ⟨hq,h.inverse_cont q.1 i q.2 hq⟩

/-- Holomorphicity of one comparison in the given fiber charts. -/
def HolIn (c : B → α → OpenPartialHomeomorph S ℂ) (a b : B) (σ : S ≃ₜ S) : Prop :=
  ∀ (i j : α) (x : S), x ∈ (c a i).source → σ x ∈ (c b j).source →
    DifferentiableAt ℂ ((c b j) ∘ σ ∘ (c a i).symm) (c a i x)

theorem holomorphic {a b : B} {σ : S ≃ₜ S} (hf : HolIn c a b σ) :
    HolomorphicMap ((h.markedCurve b).mark ∘ σ ∘ (h.markedCurve a).mark.symm) := by
  intro x
  let i := (h.hol.1 a x).choose
  let j := (h.hol.1 b (σ x)).choose
  have hi : x ∈ (c a i).source := (h.hol.1 a x).choose_spec
  have hj : σ x ∈ (c b j).source := (h.hol.1 b (σ x)).choose_spec
  change AnalyticAt ℂ ((c b j) ∘ σ ∘ (c a i).symm) (c a i x)
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hk : ContinuousAt (fun z => σ ((c a i).symm z)) (c a i x) :=
    σ.continuous.continuousAt.comp ((c a i).symm.continuousAt ((c a i).map_source hi))
  have hj' : σ ((c a i).symm (c a i x)) ∈ (c b j).source := by rwa [(c a i).left_inv hi]
  filter_upwards [(c a i).open_target.mem_nhds ((c a i).map_source hi),
    hk.eventually ((c b j).open_source.eventually_mem hj')] with z hz hz'
  simpa only [(c a i).right_inv hz] using hf i j _ ((c a i).map_target hz) hz'


theorem moving_pullback {A : Type*} [TopologicalSpace A] {q : A → B} (hq : Continuous q) :
    MovingCharts (h.markedCurve ∘ q) := by
  intro a x
  obtain ⟨i,hi⟩ := h.hol.1 (q a) x
  have hs : Continuous (fun p : A × S => (q p.1,p.2)) :=
    (hq.comp continuous_fst).prodMk continuous_snd
  have ht : Continuous (fun p : A × ℂ => (q p.1,p.2)) :=
    (hq.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun t => c (q t) i,?_,?_⟩
  · filter_upwards [(hs.continuousAt (x := (a,x))).eventually
      ((h.op i).eventually_mem hi)] with z hz
    exact ⟨h.adapted _ i _ hz,(h.cont i (q z.1,z.2) hz).comp
      (f := fun p : A × S => (q p.1,p.2)) hs.continuousAt⟩
  · filter_upwards [(ht.continuousAt (x := (a,c (q a) i x))).eventually
      ((h.hol.2.1 i).eventually_mem ((c (q a) i).map_source hi))] with z hz
    exact ⟨hz,(h.inverse_cont (q z.1) i z.2 hz).comp
      (f := fun p : A × ℂ => (q p.1,p.2)) ht.continuousAt⟩

end Charts

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates
end
