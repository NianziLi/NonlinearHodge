import NonlinearBKNMorphism.Geometry.Correspondence.PathComparison
import NonlinearBKNMorphism.Geometry.Correspondence.SheetHolomorphic

/-!
# Local lifts in a translated suspension chart

Each path chart furnishes a lift through its center in the based universal
cover. Smooth representatives in those lifts pull back to smooth gauges on
the path cover. Translating the base coordinate recovers the lift used by
the horizontal axes of a suspension. We write the two conditions of
`Siu.LiftGerm` explicitly so these local statements require only the
covering and chart modules.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
open Filter
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u

attribute [local instance] realModel realTower realManifold

variable {K : KahlerBase.{u}}

local notation "B" => K.S.model

/-- A distinguished lift of the preferred base chart through a given class. -/
def chartLift (p : PathCover K) (z : B) : K.Paths :=
  K.toPaths ((chart p).symm z)

theorem chartLift_germ (p : PathCover K) :
    ∀ᶠ w in 𝓝 (chart p p), ContinuousAt (chartLift p) w ∧
      Total.point (chartLift p w) = (chartAt B (endpoint p)).symm w := by
  have hp : p ∈ (chart p).source := mem_chart_source B p
  filter_upwards [(chart p).open_target.eventually_mem ((chart p).map_source hp)] with w hw
  exact ⟨(continuous_toPaths K).continuousAt.comp ((chart p).continuousAt_symm hw),
    branch_right p hw.2⟩

theorem chartLift_center (p : PathCover K) : chartLift p (chart p p) = K.toPaths p :=
  congrArg (fun q : PathCover K => K.toPaths q)
    ((chart p).left_inv (show p ∈ (chart p).source from mem_chart_source B p))

theorem chartLift_section (p : PathCover K) :
    ∀ᶠ q in 𝓝 p, chartLift p (chart p q) = K.toPaths q := by
  have hp : p ∈ (chart p).source := mem_chart_source B p
  filter_upwards [(chart p).open_source.eventually_mem hp] with q hq
  exact congrArg (fun r : PathCover K => K.toPaths r) ((chart p).left_inv hq)

/-- In endpoint coordinates these lifts give local representatives upstairs. -/
theorem smooth_of_liftGerm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] {H : Subgroup G}
    (f : K.Paths → G ⧸ H)
    (h : ∀ b : K.S.carrier, ∀ z ∈ (chartAt B b).target, ∀ τ : B → K.Paths,
      (∀ᶠ w in 𝓝 z, ContinuousAt τ w ∧ Total.point (τ w) = (chartAt B b).symm w) →
        ∃ a : B → G, (∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ a w) ∧
          ∀ᶠ w in 𝓝 z, QuotientGroup.mk (a w) = f (τ w))
    (p : PathCover K) :
    ∃ g : PathCover K → G, ∀ᶠ q in 𝓝 p,
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g q ∧ QuotientGroup.mk (g q) = f (K.toPaths q) := by
  have hp : p ∈ (chart p).source := mem_chart_source B p
  have hz : chart p p ∈ (chartAt B (endpoint p)).target := by
    rw [chart_apply]
    exact (chartAt B (endpoint p)).map_source (mem_chart_source _ _)
  obtain ⟨a,ha,he⟩ := h _ _ hz _ (chartLift_germ p)
  refine ⟨a ∘ chart p,?_⟩
  filter_upwards [(chart p).open_source.eventually_mem hp,chartLift_section p,
    ((chart p).continuousAt hp).eventually (ha.and he)] with q hq hl hk
  have hd : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (chart p) q :=
    contMDiffOn_chart.contMDiffAt ((chart p).open_source.mem_nhds hq)
  exact ⟨hk.1.comp q hd,hk.2.trans (congrArg f hl)⟩

namespace Axes

variable (L : ReductiveOfKahlerType K)
local notation "X" => CoverAtlas.Space (atlas K) L

/-- Undoing the centering translation identifies the horizontal slice with
a lift of the original preferred chart throughout the axis domain. -/
theorem slicePath_liftGerm (x : X) {s : B} (hs : (s,(0 : L.Y.model)) ∈ domain L x) :
    let τ := fun t => K.toPaths (slicePath L x (t - origin L x))
    ∀ᶠ w in 𝓝 (origin L x + s), ContinuousAt τ w ∧
      Total.point (τ w) = (baseChart L x).symm w := by
  intro τ
  let e := baseChart L x
  let p := path L x
  have hu := e.symm.isOpen_inter_preimage ((atlas K).sheet_open p)
  have hz : origin L x + s ∈ e.target ∩ e.symm ⁻¹' (atlas K).sheet p := hs.1
  have he : τ =
      (fun t => K.toPaths ((atlas K).branch p (e.symm t))) := by
    funext t
    dsimp only [τ]
    rw [slicePath,add_sub_cancel]
  rw [he]
  filter_upwards [hu.eventually_mem hz] with w hw
  exact ⟨(continuous_toPaths K).continuousAt.comp
    (((atlas K).sheet_continuous hw.2).comp (e.continuousAt_symm hw.1)),
    (atlas K).sheet_proj hw.2⟩

end Axes

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
