import ComplexFiberBundle.Geometry.PeriodMaps.CurveKahlerMetric
import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveFrames
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # An atlas in the one-dimensional Hodge coordinates

The given holomorphic frames and their inverses provide the coordinate
changes. No compatibility assumption on arbitrary unused charts is needed.
-/

noncomputable section
open Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.WeilCriterion

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

local notation "IC" => 𝓘(ℂ,ℂ)
local notation "I₁" => 𝓘(ℂ,Coord 1)

private theorem coordinatesFromAtlas {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (A : ι → OpenPartialHomeomorph S (Coord 1)) (ha : ∀ i, (A i).MDifferentiable IC I₁)
    (cov : ∀ s, ∃ i, s ∈ (A i).source) {P : Prop}
    (run : ∀ [ChartedSpace (Coord 1) S] [IsManifold I₁ ∞ S],
      MDifferentiable IC I₁ (id : S → S) → MDifferentiable I₁ IC (id : S → S) → P) : P := by
  choose k hk using cov
  let : ChartedSpace (Coord 1) S := {
    atlas := Set.range A
    chartAt := fun s => A (k s)
    mem_chart_source := hk
    chart_mem_atlas := fun s => ⟨k s,rfl⟩ }
  have : IsManifold I₁ ∞ S := by
    apply isManifold_of_contDiffOn
    intro a b hua hub
    obtain ⟨i,rfl⟩ := (show a ∈ Set.range A from hua)
    obtain ⟨j,rfl⟩ := (show b ∈ Set.range A from hub)
    let t := (A i).symm.trans (A j)
    have ht : t.MDifferentiable I₁ I₁ := (ha i).symm.trans (ha j)
    have hc := MultiComplexRegularity.differentiableOn_contDiffOn_complex t.open_source
      (mdifferentiableOn_iff_differentiableOn.mp ht.1)
    exact hc.mono fun z hz => hz.1
  have hn (i : ι) : (A i).MDifferentiable I₁ I₁ :=
    mdifferentiable_of_mem_atlas (I := I₁) (show A i ∈ atlas (Coord 1) S from ⟨i,rfl⟩)
  have he (s : S) : (id : S → S) =ᶠ[𝓝 s] (A (k s)).symm ∘ (A (k s)) := by
    filter_upwards [(A (k s)).open_source.mem_nhds (hk s)] with y hy
    exact ((A (k s)).left_inv hy).symm
  apply run
  · intro s
    exact (((hn (k s)).mdifferentiableAt_symm ((A (k s)).map_source (hk s))).comp s
      ((ha (k s)).mdifferentiableAt (hk s))).congr_of_eventuallyEq (he s)
  · intro s
    exact (((ha (k s)).mdifferentiableAt_symm ((A (k s)).map_source (hk s))).comp s
      ((hn (k s)).mdifferentiableAt (hk s))).congr_of_eventuallyEq (he s)

/-- Use the prescribed curve frames to work in a smooth complex atlas on
the same topological space with the one-dimensional Hodge model. Both
identity maps are complex differentiable for the stated chart structures. -/
theorem withCurveCoordinates {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    (e : Remak.CurveFrames O J) (cov : ∀ s, ∃ i, s ∈ O i) {P : Prop}
    (run : ∀ [ChartedSpace (Coord 1) S] [IsManifold I₁ ∞ S],
      MDifferentiable IC I₁ (id : S → S) → MDifferentiable I₁ IC (id : S → S) → P) : P := by
  let L : ℂ ≃L[ℂ] Coord 1 := (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)).symm
  let u := L.toHomeomorph.toOpenPartialHomeomorph
  have hu : u.MDifferentiable IC I₁ :=
    ⟨fun _ _ => L.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt,
     fun _ _ => L.symm.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt⟩
  have he (i : ι) : (e.chart i).MDifferentiable IC IC := by
    constructor
    · rw [e.source]
      exact e.hol i
    · exact e.invHol i
  refine coordinatesFromAtlas (fun i => (e.chart i).trans u) (fun i => (he i).trans hu) ?_ run
  intro s
  obtain ⟨i,hi⟩ := cov s
  exact ⟨i,e.mem hi,Set.mem_univ _⟩

end ComplexFiberBundle.Geometry.WeilCriterion
end
