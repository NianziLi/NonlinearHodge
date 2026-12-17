import ComplexFiberBundle.Geometry.KahlerFibrations.ExactRealPotential

noncomputable section
open Filter Set Metric
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Complex differentiability of a function follows from the
ordinary Fréchet condition in a patch through each point. -/
theorem mdiff_of_patches {v : Y → ℂ} {x : Y}
    (hv : ∀ (c : Patch n Y) z, z ∈ c.dom → c.param z = x →
      DifferentiableAt ℂ (v ∘ c.param) z) :
    MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) v x := by
  obtain ⟨d,_,hx⟩ := smoothPatchCover (n := n) x
  obtain ⟨hd,he,hg⟩ := readSpec d hx
  apply ((hv d _ hd he).mdifferentiableAt.comp x hg).congr_of_eventuallyEq
  filter_upwards [d.openImage.mem_nhds hx] with y hy
  exact congrArg v (readSpec d hy).2.1.symm

/-- A complex patch is a smooth real parametrization of the underlying
real manifold. This conversion needs no change of charted space. -/
theorem real_patch_regular (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ c.param z := by
  have h := (allPatchesSmooth c).1.contMDiffAt (c.openDom.mem_nhds hz)
  have hc := (contMDiffAt_iff.mp h).2
  change ContDiffWithinAt ℂ ∞ ((chartAt (Coord n) (c.param z)) ∘ c.param)
    (range (@id (Coord n))) z at hc
  rw [range_id,contDiffWithinAt_univ] at hc
  refine contMDiffAt_iff.mpr ⟨h.continuousAt,?_⟩
  exact (hc.restrict_scalars ℝ).contDiffWithinAt

theorem smooth_on_patches {v : Y → ℂ} {x : Y}
    (hv : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℂ) ∞ v x) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) (he : c.param z = x) :
    ContDiffAt ℝ ∞ (v ∘ c.param) z :=
  (hv.comp_of_eq (real_patch_regular c hz) he).contDiffAt

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
