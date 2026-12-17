import ComplexFiberBundle.Geometry.Mabuchi.BesselFreeze
import ComplexFiberBundle.Geometry.Mabuchi.BesselLocalDifferences
import ComplexFiberBundle.Geometry.Mabuchi.SmoothOfBoundedDiff

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E ι I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

variable [DecidableEq ι] (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
  {U : Set E} (hU : IsOpen U) {x₀ : E} (hx : x₀ ∈ U)
  {P R : ι → ι → E → ℝ} {Q S : ι → E → ℝ}
  (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) U)
  (hQ : ∀ i, ContDiffOn ℝ ∞ (Q i) U)
  (hR : ∀ i j, ContDiffOn ℝ ∞ (R i j) U)
  (hS : ∀ i, ContDiffOn ℝ ∞ (S i) U)
  (h0 : ∀ i j, P i j x₀ = if i = j then 1 else 0)
  {u : E → ℝ} (hu : MemLp u 2 μ)
  (he : ∀ f, TestOn U f → (∫ x in U, u x * fourth b P Q R S f x ∂μ) = 0)

include hU hx hP hQ hR hS h0 hu he

/-- A square-integrable weak solution agrees near the normalized center
with a globally smooth real function. -/
theorem weak_smooth_near :
    ∃ (V : Set E) (g : E → ℝ), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ContDiff ℝ ∞ g ∧ u =ᵐ[μ.restrict V] g := by
  obtain ⟨W,d,w,δ,hW,hxW,hsub,hmem,hδ,hsmall,hd,hbound,hw,heq⟩ :=
    freeze b μ hU hx hP hQ hR hS h0 hu he
  obtain ⟨χ,hχ,_,h1⟩ := local_cutoff (hW.mem_nhds hxW)
  obtain ⟨V,hV,ho,hx'⟩ := _root_.eventually_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 x₀, x ∈ W from hW.mem_nhds hxW).and h1)
  have hb := local_bounded_diff b μ W u hmem d w δ hδ hsmall hd hbound hw heq χ hχ
  obtain ⟨g,hg,ha⟩ := smooth_of_boundedDiff b μ (u * χ) hχ.1.2.mul_left (hmem χ hχ) hb
  refine ⟨V,g,ho,hx',fun x h => hsub (hV x h).1,hg,?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae ha] with x hx' he'
  simpa only [Pi.mul_apply,(hV x hx').2,mul_one] using he'

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
