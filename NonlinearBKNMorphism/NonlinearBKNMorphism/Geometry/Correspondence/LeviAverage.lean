import NonlinearBKNMorphism.Geometry.Correspondence.AveragePullback
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# Levi form of the mean of local potentials

A compact parameter space need not carry a smooth structure. We use the
ambient extensions in SmoothFamily to pass the Levi form through a
probability integral in any holomorphic coordinate system.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter Set MeasureTheory Subfibrations
open scoped Manifold ContDiff Topology

variable {K W : Type*} {E : Type} [TopologicalSpace K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
namespace SmoothFamily

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {f : E → K → ℝ} (hf : SmoothFamily W U f) (ho : IsOpen U)

variable [MeasurableSpace K] [OpensMeasurableSpace K] [CompactSpace K]
    (μ : Measure K) [IsFiniteMeasure μ]

include hf ho in
theorem levi_mean {x : E} (hx : x ∈ U) (u v : E) :
    levi (fun z => ∫ k, f z k ∂μ) x ![u,v] =
      ∫ k, levi (fun z => f z k) x ![u,v] ∂μ := by
  let L (a b : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)

  let d := fun y k => fderiv ℝ (fun z => f z k) y
  have hd : SmoothFamily W U d := hf.derivative ho
  have he : fderiv ℝ (fun z => ∫ k, f z k ∂μ) =ᶠ[𝓝 x] fun z => ∫ k, d z k ∂μ := by
    filter_upwards [ho.mem_nhds hx] with y hy using (hf.integral_derivative ho μ hy).fderiv
  rw [levi_apply ((hf.integral_smooth ho μ).contDiffAt (ho.mem_nhds hx)),
    he.fderiv_eq,(hd.integral_derivative ho μ hx).fderiv]
  have hi := (hd.derivative ho).integrable ho μ hx
  refine (congrArg₂ (fun s t : ℝ => s-t)
    ((L v (Complex.I • u)).integral_comp_comm hi).symm
    ((L u (Complex.I • v)).integral_comp_comm hi).symm).trans ?_
  rw [← integral_sub ((L v (Complex.I • u)).integrable_comp hi)
    ((L u (Complex.I • v)).integrable_comp hi)]
  apply integral_congr_ae
  filter_upwards with k
  rw [levi_apply ((hf.slice k).contDiffAt (ho.mem_nhds hx))]
  rfl

end SmoothFamily

namespace SmoothActionFamily

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Y] [ChartedSpace V Y]
  {a : K → Y → Y} (ha : SmoothActionFamily W V a)
  {r : Y → ℝ} (hr : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ r)

include ha hr in
theorem translated_functions {p : E → Y} (hp : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ p U)
    {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d U) :
    SmoothFamily W U (fun x k => d x + r (a k (p x))) := by
  intro k
  obtain ⟨s,b,hs,hb,he⟩ := ha k
  refine ⟨s,fun x w => d x + r (b w (p x)),hs,?_,?_⟩
  · have h₁ : ContMDiffOn 𝓘(ℝ,E × W) 𝓘(ℝ,E) ∞ Prod.fst (U ×ˢ (univ : Set W)) :=
      contDiff_fst.contMDiff.contMDiffOn
    have h₂ : ContMDiffOn 𝓘(ℝ,E × W) 𝓘(ℝ,W) ∞ Prod.snd (U ×ˢ (univ : Set W)) :=
      contDiff_snd.contMDiff.contMDiffOn
    have h := (hr.comp hb).comp_contMDiffOn (h₂.prodMk (hp.comp h₁ (fun _ hz => hz.1)))
    exact (hd.comp (contDiff_fst.contDiffOn (s := U ×ˢ (univ : Set W))) (fun _ hz => hz.1)).add
      (contMDiffOn_iff_contDiffOn.mp h)
  filter_upwards [he] with l hl x _
  rw [hl]

end SmoothActionFamily
end NonlinearBKNMorphism.ProjectiveMonodromy
