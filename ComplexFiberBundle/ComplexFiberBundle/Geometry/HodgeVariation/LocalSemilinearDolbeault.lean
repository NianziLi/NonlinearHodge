import ComplexFiberBundle.Geometry.HodgeVariation.DiskIntegralSolution
import ComplexFiberBundle.Geometry.HodgeVariation.RescaleSolution

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open LocalDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


/-- A smooth local solution of the vector-valued semilinear Dolbeault
equation, with freely prescribed value at the centre. -/
theorem local_dbar {d : ℕ}
    (F : ℂ × (Fin d → ℂ) → (Fin d → ℂ)) (p : ℂ) (y : Fin d → ℂ)
    (h : ∀ᶠ z in 𝓝 (p,y), ContDiffAt ℝ ∞ F z) :
    ∃ f : ℂ → Fin d → ℂ, f p = y ∧ ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z ∧
      ∀ i, dbar (fun w => f w i) z 1 = F (z,f z) i := by
  obtain ⟨r,q,hr,hs,hq⟩ := diskIntegralSolution F p y h
  let u := fun w => r • (fullSol q w - fullSol q 0)
  have hu : u 0 = 0 := by simp [u]
  refine rescaleSolution F p y r hr u hu ?_
  let j := fun z : ℂ => (p + r • z,y + u z)
  have tj : Tendsto j (𝓝 0) (𝓝 (p,y)) := by
    have hc : Continuous j := by unfold j u; have := fullSol_continuous q; fun_prop
    simpa only [j,smul_zero,hu,add_zero] using hc.tendsto 0
  have hj : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (F ∘ j) z := by
    filter_upwards [hs,tj.eventually h] with z hz hf
    apply hf.comp z
    change ContDiffAt ℝ ∞ u z at hz
    unfold j
    fun_prop
  have he : ∀ᶠ z in 𝓝 0, ∀ i : Fin d, extend (coordMap i q) z = (F ∘ j) z i := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) smallCut.rIn_pos] with z hz
    intro i
    have he := extend_formula q (F ∘ j) (t := 0) (by norm_num)
      (by simpa only [Function.comp_apply,j,u,add_zero] using hq) z i
    rwa [add_zero,smallCut.one_of_mem_closedBall hz,one_smul] at he
  filter_upwards [hs,hj.eventually_nhds,he.eventually_nhds] with z hz hf he'
  refine ⟨hz,fun i => ?_⟩
  have hreg : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 (extend (coordMap i q)) w := by
    filter_upwards [hf,he'.eventually_nhds] with w hw hew
    have hp := (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℂ).contDiff.contDiffAt.comp w hw
    exact (hp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).congr_of_eventuallyEq
      (hew.mono fun _ e => e i)
  obtain ⟨hd,hdbar⟩ := local_transform (extend_continuous (coordMap i q))
    (extend_compact (coordMap i q)) hreg
  let R : ℂ →L[ℂ] ℂ := r • ContinuousLinearMap.id ℂ ℂ
  let f := transform cauchyKernel (extend (coordMap i q))
  change dbar (R ∘ (fun w => f w - f 0)) z 1 = _
  rw [dbar_holomorphic_comp R.differentiableAt (hd.sub_const _), R.hasFDerivAt.fderiv,
    dbar_sub_holomorphic hd (differentiableAt_const _),hdbar,he'.self_of_nhds i]
  rfl


end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
