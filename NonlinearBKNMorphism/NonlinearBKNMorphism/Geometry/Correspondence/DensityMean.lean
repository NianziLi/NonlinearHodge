import NonlinearBKNMorphism.Geometry.Correspondence.AverageKahler
import NonlinearBKNMorphism.Geometry.Correspondence.LeviAverage
import NonlinearBKNMorphism.Geometry.Correspondence.DensityTranslation

/-!
# The mean of the logarithmic density ratio

On the real compact form we average against probability Haar measure.
The mean is smooth on the full fiber, including when the group acts
nontrivially on the set of connected components.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open Coupling Coupling.Global ProjectiveMonodromy SuspendedMetric
open RicciVolume Subfibrations
open private coefficientLog coefficientLog_smooth from NonlinearBKNMorphism.Geometry.Correspondence.RicciFrames
open scoped Manifold Topology ContDiff

attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "C" => (MatrixMetric.group m : Type)


local notation "R" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℂ,V)
local notation "U₀" => 𝓘(ℝ,ℝ)

def meanLog (r : Y → ℝ) (y : Y) : ℝ :=
  ∫ k : C, r (L.act k.val y) ∂m.compactHaar

theorem meanLog_fixed (r : Y → ℝ) (a : C) (y : Y) :
    m.meanLog r (L.act a.val y) = m.meanLog r y := by
  refine Eq.trans ?_ (integral_mul_right_eq_self (μ := m.compactHaar)
    (fun k : C => r (L.act k.val y)) a)
  apply integral_congr_ae
  filter_upwards with k
  exact congrArg r (mul_smul k.val a.val y).symm

variable {r : L.Y.carrier → ℝ} (hr : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ r)

include hr in
theorem meanLog_smooth : ContMDiff R U₀ ∞ (m.meanLog r) := by
  intro y
  let e := chartAt V y
  have hy : y ∈ e.source := mem_chart_source _ _
  have hu : ContMDiffOn R R ∞ e.symm e.target := contMDiffOn_chart_symm
  have hs := m.compact_translates.translated_functions hr hu
    (contDiffOn_const (c := (0 : ℝ)))
  have he : ContDiffOn ℝ ∞ (m.meanLog r ∘ e.symm) e.target := by
    simpa only [zero_add,Function.comp_def,meanLog] using hs.integral_smooth e.open_target m.compactHaar
  have hc : ContMDiffAt R R ∞ e y :=
    (contMDiffOn_chart (I := R) (n := ∞) (x := y)).contMDiffAt (e.open_source.mem_nhds hy)
  have hd : ContMDiffAt R U₀ ∞ (m.meanLog r ∘ e.symm) (e y) :=
    contMDiffAt_iff_contDiffAt.mpr (he.contDiffAt (e.open_target.mem_nhds (e.map_source hy)))
  apply (hd.comp y hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  exact congrArg (m.meanLog r) (e.left_inv hz).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : E ≃ₗ[ℂ] L.Y.model)

include hr in
theorem meanLog_levi {φ : V → Y} {z : V}
    (hφ : ∀ᶠ x in 𝓝 z, MDifferentiableAt J J φ x)
    (hi : Function.Injective (D V V φ z)) (u v : V) :
    levi (fun x => coefficientLog L m.form b φ x + m.meanLog r (φ x)) z ![u,v] =
      ∫ k : C, levi (fun x => coefficientLog L m.form b φ x + r (L.act k.val (φ x))) z
        ![u,v] ∂m.compactHaar := by
  let d := coefficientLog L m.form b φ
  have reg : ∀ᶠ x in 𝓝 z, (∀ᶠ t in 𝓝 x, MDifferentiableAt J J φ t) ∧
      Function.Injective (D V V φ x) := (eventually_eventually_nhds.mpr hφ).and
        (injective_near L hφ hi)
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp reg
  have hd : ContDiffOn ℝ ∞ d U :=
    fun x hx => (coefficientLog_smooth L m.form m.kahler b (hU hx).1 (hU hx).2).contDiffWithinAt
  have h : MDifferentiableOn J J φ U :=
    fun _ hx => (hU hx).1.self_of_nhds.mdifferentiableWithinAt
  have h' := smoothOn_of_complex ho (holomorphic_smoothOn ho h)
  have hs := m.compact_translates.translated_functions hr h' hd
  have hr' := m.compact_translates.translated_functions hr h'
    (contDiffOn_const (c := (0 : ℝ)))
  have he : (fun x => d x + m.meanLog r (φ x)) =ᶠ[𝓝 z]
      fun x => ∫ k : C, d x + r (L.act k.val (φ x)) ∂m.compactHaar := by
    filter_upwards [ho.mem_nhds hz] with x hx
    have i : Integrable (fun k : C => r (L.act k.val (φ x))) m.compactHaar := by
      simpa only [zero_add] using hr'.integrable ho m.compactHaar hx
    rw [integral_add (integrable_const _) i,integral_const]
    simp only [probReal_univ,one_smul,meanLog]
  rw [levi_congr he]
  exact hs.levi_mean ho m.compactHaar hz u v

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
