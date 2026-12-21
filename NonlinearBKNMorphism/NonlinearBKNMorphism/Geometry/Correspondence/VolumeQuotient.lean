import NonlinearBKNMorphism.Geometry.Correspondence.PositiveDensity

/-!
# Comparison of positive volume densities

The log quotient of two determinant metrics is a global smooth
function. This permits an average relative to a fixed invariant metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ProjectiveMonodromy RicciGenerator HarmonicMetric.DetMetric Coupling.Global
open Subfibrations SuspendedMetric.Kahler Filter Set
open scoped Manifold ContDiff Topology
open private real_derivative from NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler
open private coefficientLog coefficientLog_smooth smooth_parameter from NonlinearBKNMorphism.Geometry.Correspondence.RicciFrames

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  {g f : SuspendedMetric.Tensor L.Y}
  (hg : SuspendedMetric.Kahler L.Y g) (hf : SuspendedMetric.Kahler L.Y f)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃ₗ[ℂ] L.Y.model)

local notation "Y" => L.Y.carrier
local notation "V" => L.Y.model
local notation "J" => 𝓘(ℂ,V)
local notation "R" => 𝓘(ℝ,V)

include hg hf in
theorem smooth_quotient : ContMDiff R 𝓘(ℝ,ℝ) ∞ (logVolume L g b - logVolume L f b) := by
  intro y
  let e := chartAt V y
  have hy : y ∈ e.source := mem_chart_source V y
  have h := (localDensity_smooth L g hg b y (e.map_source hy)).sub
    (localDensity_smooth L f hf b y (e.map_source hy))
  have h' := contMDiffAt_iff_contDiffAt.mpr h
  have hc : ContMDiffAt R R ∞ e y :=
    (contMDiffOn_chart (I := R) (n := ∞) (x := y)).contMDiffAt (e.open_source.mem_nhds hy)
  apply (h'.comp y hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  simp only [Function.comp_apply,Pi.sub_apply,localDensity,show (chartAt V y).symm (e z) = z from
    e.left_inv hz,add_sub_add_right_eq_sub]

/-- The full-rank locus is open, tested in a fixed chart of the target. -/
theorem injective_near {φ : V → Y} {z : V}
    (hφ : ∀ᶠ x in 𝓝 z, MDifferentiableAt J J φ x) (hi : Function.Injective (D V V φ z)) :
    ∀ᶠ x in 𝓝 z, Function.Injective (D V V φ x) := by
  let e := chartAt V (φ z)
  have hz : φ z ∈ e.source := mem_chart_source _ _
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp hφ
  have h := smoothOn_of_complex ho (holomorphic_smoothOn ho
    (show MDifferentiableOn J J φ U from fun _ hx => (hu hx).mdifferentiableWithinAt))
  have hc : ContMDiffOn R R ∞ e e.source := contMDiffOn_chart
  have ht := h.contMDiffAt (ho.mem_nhds hm)
  have hd : ContDiffAt ℝ ∞ (e ∘ φ) z :=
    contMDiffAt_iff_contDiffAt.mp ((hc.contMDiffAt (e.open_source.mem_nhds hz)).comp z ht)
  have he : ∀ᶠ x in 𝓝 z, fderiv ℝ (e ∘ φ) x = (D V V e (φ x)).comp (D V V φ x) := by
    filter_upwards [ho.mem_nhds hm, ht.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hz)] with x hx hx'
    have he' := mfderiv_comp x ((hc.contMDiffAt (e.open_source.mem_nhds hx')).mdifferentiableAt
      (by simp)) ((h.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at he'
    exact he'
  have hinj : Function.Injective (fderiv ℝ (e ∘ φ) z) := by
    rw [he.self_of_nhds]
    have he₀ : Function.Injective (D V V e (φ z)) := by
      have h := mfderiv_extChartAt_self (I := R) (x := φ z)
      change D V V e (φ z) = ContinuousLinearMap.id ℝ V at h
      rw [h]
      exact Function.injective_id
    exact he₀.comp hi
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have hi' := (hd.fderiv_right (m := ∞) (by simp)).continuousAt.eventually
    (ContinuousLinearMap.isOpen_injective.eventually_mem hinj)
  filter_upwards [he,hi'] with x h₁ h₂
  intro a c hac
  apply h₂
  rw [h₁,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hac]

include hg hf in
theorem compare_coefficients {φ : V → Y} {z : V}
    (hφ : ∀ᶠ x in 𝓝 z, MDifferentiableAt J J φ x) (hi : Function.Injective (D V V φ z)) :
    coefficientLog L g b φ =ᶠ[𝓝 z] fun x =>
      coefficientLog L f b φ x + (logVolume L g b - logVolume L f b) (φ x) := by
  filter_upwards [hφ,smooth_parameter L hφ,injective_near L hφ hi] with x hc hr hx
  let T : V →L[ℂ] V := mfderiv J J φ x
  have he (u : V) : D V V φ x u = T u := real_derivative hc hr u
  have ht : Function.Injective T := fun a c h => hx ((he a).trans (h.trans (he c).symm))
  simp only [coefficientLog,he,Pi.sub_apply]
  rw [(logVolume_pull L g hg b (φ x) ht).1,(logVolume_pull L f hf b (φ x) ht).1]
  ring

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume
