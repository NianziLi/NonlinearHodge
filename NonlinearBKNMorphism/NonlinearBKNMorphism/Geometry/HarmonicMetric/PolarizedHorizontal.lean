import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedDefect
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedMixed

/-!
# Horizontal curvature in a reduction of a polarized bundle

A horizontal vector of the Chern connection and its complex rotation
are tangent to the reduction. Compare the logarithmic metric on the
associated bundle with the fixed metric in reduction frames along
curves tangent to these two vectors.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized

open Filter Coupling.Global Subfibrations
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {κ : Type*} {L : LineAtlas n Y κ} {om : Forms n Y}
    {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
    [IsScalarTower ℝ ℂ A] [TopologicalSpace X] [ChartedSpace A X]
    {Q : Bochner.Line.Atlas A X} {S : Type*} [TopologicalSpace S] {π : X → S}

local notation "E" => Coord n


namespace Reduction


variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    [FiniteDimensional ℂ A] [IsManifold 𝓘(ℂ,A) 1 X]
    (R : Reduction π Q L om)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (hπ : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ π)
    (ρ : SmoothPartitionOfUnity S 𝓘(ℝ,B) S Set.univ) (hρ : ρ.IsSubordinate R.U)
    {f : κ → Y → ℝ} (ho : Kahler om) (hf : Metric L f) (he : ChernEquals L om f)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T]
    [IsScalarTower ℝ ℂ T]

local notation "Z" => T × Coord n

private theorem zero_on_plot (H : Bochner.Line.Atlas A X)
    {q : T × Coord n → X} {z : T × Coord n}
    (hq : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,A) ∞ q z) (v w : Z)
    (hz : levi (H.logWeight (q z) ∘ q) z ![v,w] = 0) :
    val H.c₁ (q z) ![D Z A q z v,D Z A q z w] = 0 := by
  let _ := complexAtlasSmooth A X
  let c := chartAt A (q z)
  have hc : q z ∈ c.source := mem_chart_source _ _
  have hh : H.logWeight (q z) ∘ q =ᶠ[𝓝 z] H.weightChart (q z) (q z) ∘ (c ∘ q) := by
    filter_upwards [hq.continuousAt.eventually (c.open_source.eventually_mem hc)] with y hy
    change H.logWeight (q z) (q y) = H.logWeight (q z) (c.symm (c (q y)))
    rw [c.left_inv hy]
  have ht : ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,A) ∞ c (q z) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
  have hu : c.symm (c (q z)) ∈ H.U (q z) := by rw [c.left_inv hc]; exact H.center _
  have hk := ddc_local hh (H.chart_log _ (c.map_source hc) hu)
    (ht.comp z hq) ((smoothAt_of_complex ht).comp z (smoothAt_of_complex hq))
  have de (u : Z) : D Z A (c ∘ q) z u = D Z A q z u :=
    (DFunLike.congr_fun (mfderiv_comp z ((smoothAt_of_complex ht).mdifferentiableAt (by simp))
      ((smoothAt_of_complex hq).mdifferentiableAt (by simp))) u).trans
      (Bochner.Line.Atlas.chart_center (B := A) (q z) (D Z A q z u))
  change levi (H.logWeight (q z) ∘ q) z = _ at hk
  rw [hk,ContinuousAlternatingMap.compContinuousLinearMap_apply] at hz
  have ht' : (fun i => D Z A (c ∘ q) z (![v,w] i)) =
      ![D Z A q z v,D Z A q z w] := by
    funext i
    fin_cases i
    · exact de v
    · exact de w
  change levi (H.weightChart (q z) (q z)) (c (q z))
    (fun i => D Z A (c ∘ q) z (![v,w] i)) = 0 at hz
  rw [ht'] at hz
  exact (congrArg ((-(4 * Real.pi)⁻¹ : ℝ) * ·) hz).trans (mul_zero _)

include ho he in
theorem horizontal {U : Set T} {p v : T} {z : Coord n} {j : κ}
    {q : T × Coord n → X} {a : T × Coord n → ℂ}
    (hq : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,A) ∞ q (p,z))
    (ha : ContDiffAt ℂ ∞ a (p,z)) (hv : Through U p v) (hi : Through U p (Complex.I • v))
    {V : Set (Coord n)} (hV : V ∈ 𝓝 z) {χ : Coord n → Y} (hχ : ContinuousAt χ z)
    (hc : ∀ᶠ r in 𝓝 p, r ∈ U → ∃ s, R.InFrame s (q (p,z)) j χ V
      (fun y => q (r,y)) (fun y => a (r,y))) (w : Coord n) :
    val (R.metric hπ ρ hρ hf).c₁ (q (p,z))
      ![D Z A q (p,z) (v,0),D Z A q (p,z) (0,w)] = 0 := by
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace E Y
  let H := R.metric hπ ρ hρ hf
  have hp : p ∈ U := by
    obtain ⟨c,ht,_,hu⟩ := hv
    exact ht ▸ hu.self_of_nhds
  obtain ⟨s,h⟩ := hc.self_of_nhds hp
  have hk : ContDiffAt ℝ ∞ (H.logWeight (q (p,z)) ∘ q) (p,z) := by
    have hl := ((H.smooth _ _ (H.center _)).comp (p,z) (smoothAt_of_complex hq)).contDiffAt
    exact hl.log (H.pos _ _ (H.center _)).ne'
  apply zero_on_plot H hq
  refine mixed_of_reduction hk ha (h.nonzero z (mem_of_mem_nhds hV)) hv hi ?_ w
  filter_upwards [hV,hχ.eventually (isOpen_connectedComponent.eventually_mem
    (mem_connectedComponent (x := χ z)))] with y hy hyc
  filter_upwards [hc] with r hr hru
  obtain ⟨s',h'⟩ := hr hru
  exact (R.metric_difference ho hf he h' hπ ρ hρ hy (mem_of_mem_nhds hV) hyc).trans
    (R.metric_difference ho hf he h hπ ρ hρ hy (mem_of_mem_nhds hV) hyc).symm

end Reduction
end NonlinearBKNMorphism.Polarized
