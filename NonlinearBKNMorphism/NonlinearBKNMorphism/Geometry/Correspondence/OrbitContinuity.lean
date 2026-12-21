import NonlinearBKNMorphism.Geometry.Correspondence.FlowAverage
import NonlinearBKNMorphism.Analysis.Vanishing.UniformPullback
import NonlinearBKNMorphism.Analysis.Vanishing.ParametricPullback

/-!
# Covector pullbacks along the flow and its real orbit closure

Matrix logarithms give local ambient extensions for translates by the
orbit closure. The complex flow itself has a smooth homotopy to the
identity at every complex time. Thus one integral bound applies to all
complex times and any fixed finite family of compact coordinate sets.
-/

noncomputable section

namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open Coupling Coupling.Global Graphs.Suspension.PathCover
open SuspendedMetric.Kahler Bochner
open scoped Manifold ContDiff Topology

universe u

attribute [local instance] realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "W" => ReductiveGroup.Lie (ReductiveOfKahlerType.G L)
local notation "J" => 𝓘(ℝ,V)

variable (v : L.G.Lie) (α : L.Y.carrier → L.Y.model →L[ℝ] ℂ)
local notation "C" => (L.G.flowClosure v : Type)

theorem orbit_translates (hα : ChartSmooth α) (p : Y) :
    SmoothFamily W (chartAt V p).target
      (fun z (k : C) => coordinatePull α (L.act k.val) p z) := by
  intro k
  obtain ⟨s,b,hs,hb,he⟩ := closure_translates L v k
  refine ⟨s,fun z t => coordinatePull α (b t) p z,hs,?_,?_⟩
  · rintro ⟨z,t⟩ hzt
    have hd := smooth_coordinatePull α hα b.uncurry hb p t z hzt.1
    exact (hd.comp (z,t) (contDiffAt_snd.prodMk contDiffAt_fst)).contDiffWithinAt
  · filter_upwards [he] with l hl
    intro z _
    exact congrArg (fun f => coordinatePull α f p z) hl

theorem orbit_continuous (hα : ChartSmooth α) (p : Y) (A : Set V)
    (hA : A ⊆ (chartAt V p).target) :
    Continuous (fun q : C × ↥A => coordinatePull α (L.act q.1.val) p q.2.val) := by
  have hc := (orbit_translates L v α hα p).continuous (chartAt V p).open_target
  have he : Continuous (fun q : C × ↥A => (q.2.val,q.1)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  exact hc.comp_continuous he (fun q => ⟨hA q.2.property,mem_univ _⟩)

theorem flow_smooth_uncurry :
    ContMDiff (𝓘(ℝ,ℂ).prod J) J ∞ (flow L v).uncurry := by
  have hs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,W) ∞ (fun t : ℂ => t • v) :=
    (contDiff_id.smul contDiff_const).contMDiff
  have h₁ : ContMDiff (𝓘(ℝ,ℂ).prod J) 𝓘(ℝ,ℂ) ∞ (Prod.fst : ℂ × Y → ℂ) :=
    contMDiff_fst
  have h₂ : ContMDiff (𝓘(ℝ,ℂ).prod J) J ∞ (Prod.snd : ℂ × Y → Y) := contMDiff_snd
  have hh := (param_action_smooth L 1).comp ((hs.comp h₁).prodMk h₂)
  exact hh

theorem flow_slice_holomorphic (t : ℂ) :
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (flow L v t) :=
  (show ComplexManifold.HolomorphicMap L.Y L.Y from
    (L.action (L.G.param 1 (t • v))).asIso.hom).holomorphic

theorem flow_homotopy (t : ℂ) :
    ∃ H : ℝ × Y → Y, ContMDiff (𝓘(ℝ,ℝ).prod J) J ∞ H ∧
      (∀ y, H (0,y) = y) ∧ (∀ y, H (1,y) = flow L v t y) := by
  refine ⟨fun a => flow L v ((a.1 : ℂ) * t) a.2,?_,?_,?_⟩
  · have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (fun s : ℝ => (s : ℂ) * t) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff
    have h₁ : ContMDiff (𝓘(ℝ,ℝ).prod J) 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ × Y → ℝ) :=
      contMDiff_fst
    have h₂ : ContMDiff (𝓘(ℝ,ℝ).prod J) J ∞ (Prod.snd : ℝ × Y → Y) := contMDiff_snd
    have hh := (flow_smooth_uncurry L v).comp ((hs.comp h₁).prodMk h₂)
    exact hh
  · intro y
    simp only [Complex.ofReal_zero,zero_mul,flow_zero]
  · intro y
    simp only [Complex.ofReal_one,one_mul]

local instance orbitBorelModel (M : ComplexManifold.{u}) : MeasurableSpace M.model := borel _
local instance orbitBorel (M : ComplexManifold.{u}) : BorelSpace M.model := ⟨rfl⟩

theorem orbit_pull_finite [CompactSpace Y] (hc : ChartContinuous α)
    {g : SuspendedMetric.Tensor L.Y} (h : SuspendedMetric.Kahler L.Y g)
    {ι : Type*} [Fintype ι] (x : ι → Y) (A : ι → Set V)
    (hA : ∀ i, IsCompact (A i)) (ha : ∀ i, A i ⊆ (chartAt V (x i)).target) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℂ,
      (∑ i, ∫ z in A i, ‖coordinatePull α (flow L v t) (x i) z‖
        ∂(realReference V).addHaar) ≤ B := by
  obtain ⟨B,hB,hB'⟩ := h.coordinatePull_finite α hc x A hA ha
  refine ⟨B,hB,?_⟩
  intro t
  obtain ⟨H,hH,h₀,h₁⟩ := flow_homotopy L v t
  exact hB' _ (flow_slice_holomorphic L v t) H hH h₀ h₁

end NonlinearBKNMorphism.ProjectiveMonodromy
