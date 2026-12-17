import ComplexFiberBundle.Geometry.KahlerFibrations.CompactVelocity
import ComplexFiberBundle.Geometry.KahlerFibrations.FrameVelocity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {g : ℕ → Bihol n Y} {r : ℕ → ℝ} {W : ↥(holFields (Coord n) Y)}
open FiberCalculus
local notation "Z" => Coord n

namespace CompactVelocity

omit [BorelSpace Y] [MeasurableSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem scalarLimit (hv : CompactVelocity g r W)
    (ht : Tendsto r atTop (𝓝 0)) (pos : ∀ m, 0 < r m)
    {f : Y → ℂ} {y : Y} (hf : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) f y) :
    Tendsto (fun m => (f ((g m).e y) - f y) / (r m : ℂ)) atTop
      (𝓝 (tangentD ℝ Z ℂ f y (W.val y))) := by
  let e := chartAt Z y
  let d := fun m => e ((g m).e y) - origin Z y
  have hv' := hv.point y
  have h0 (m : ℕ) : (r m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos m).ne'
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := ((Complex.continuous_ofReal.tendsto 0).comp ht).smul hv'
    simpa only [Function.comp_apply,Complex.ofReal_zero,zero_smul,smul_inv_smul₀ (h0 _)] using h
  have h := hf.hasMFDerivAt.2
  change HasFDerivWithinAt (f ∘ e.symm) (tangentD ℂ Z ℂ f y)
    (Set.range (@id Z)) (origin Z y) at h
  rw [Set.range_id] at h
  have lim := h.lim hd (Eventually.of_forall fun m => mem_univ _) hv'
  rw [(realTangent hf).2]
  apply lim.congr'
  have hy : y ∈ e.source := mem_chart_source Z y
  filter_upwards [(hv y {y} isCompact_singleton (singleton_subset_iff.mpr hy)).1] with m hm
  have he := hm (mem_singleton y)
  change (r m : ℂ)⁻¹ • (f (e.symm (e y + (e ((g m).e y) - e y))) - f (e.symm (e y))) = _
  rw [add_sub_cancel,e.left_inv he,e.left_inv hy,smul_eq_mul,div_eq_mul_inv,mul_comm]

end CompactVelocity

theorem transitionDifferentiable (L : LineAtlas n Y ι) (i l : ι)
    {y : Y} (hi : y ∈ L.U i) (hl : y ∈ L.U l) :
    MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) (L.τ i l) y := by
  obtain ⟨c,hc⟩ := patchCover (n := n) y
  obtain ⟨hx,he,hd⟩ := readSpec c hc
  have h := L.hol i l c _ hx (he.symm ▸ hi) (he.symm ▸ hl)
  apply ((h.differentiableAt (by simp)).mdifferentiableAt.comp y hd).congr_of_eventuallyEq
  filter_upwards [c.openImage.eventually_mem hc] with z hz
  exact congrArg (L.τ i l) (readSpec c hz).2.1.symm

theorem transitionLimit (L : LineAtlas n Y ι) (hv : CompactVelocity g r W)
    (ht : Tendsto r atTop (𝓝 0)) (pos : ∀ m, 0 < r m)
    (i l : ι) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom)
    (hi : c.param x ∈ L.U i) (hl : c.param x ∈ L.U l) :
    Tendsto (fun m => (L.τ i l ((g m).e (c.param x)) / L.τ i l (c.param x) - 1) /
      (r m : ℂ)) atTop
      (𝓝 (fderiv ℂ (L.τ i l ∘ c.param) x (patchField W c x) / L.τ i l (c.param x))) := by
  have hf := transitionDifferentiable L i l hi hl
  have hm := hv.scalarLimit ht pos hf
  rw [FrameVelocity.scalar_field hx ((L.hol i l c x hx hi hl).differentiableAt (by simp))] at hm
  apply (hm.div_const (L.τ i l (c.param x))).congr'
  filter_upwards with m
  rw [div_right_comm,sub_div,div_self (L.nonzero i l _ hi hl)]

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
