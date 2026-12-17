import ComplexFiberBundle.Geometry.HodgeVariation.TranslatedDiskSolutions

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open LocalDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {d : ℕ}

/-- Obtain a nonzero scale and a normalized smooth solution germ. -/
theorem diskIntegralSolution (F : ℂ × Vec d → Vec d) (p : ℂ) (y : Vec d)
    (h : ∀ᶠ z in 𝓝 (p,y), ContDiffAt ℝ ∞ F z) :
    ∃ (r : ℝ) (q : Maps d), r ≠ 0 ∧
      let u := fun w => r • (fullSol q w - fullSol q 0)
      (∀ᶠ z in 𝓝 (0:ℂ), ContDiffAt ℝ ∞ u z) ∧
      ∀ z : ↥Disk, q z = smallCut z.val • F (p + r • z.val,y + u z.val) := by
  obtain ⟨Q,hQ⟩ := diskSource F p y h
  have hN := hQ.mono fun x hx => vectorSol.contDiff.contDiffAt.comp x hx.1
  have hn := hQ.mono fun x hx => normalizedSol.contDiff.contDiffAt.comp x hx.1
  obtain ⟨U,_,hU,hu⟩ := smallSolution (vectorSol ∘ Q) hN
  obtain ⟨V,hV₀,hV,_⟩ := smallSolution (normalizedSol ∘ Q) hn
  let m := fun r => displaced r (0:Maps d)
  let v := fun r => V (m r)
  let a := fun r => displaced r (v r)
  let b := fun r => displaced r (shiftConstant r (Q (a r)))
  have cm : Continuous m := by unfold m displaced; fun_prop
  have tm : Tendsto m (𝓝 0) (𝓝 0) := cm.tendsto 0
  have tv : Tendsto v (𝓝 0) (𝓝 0) := by
    have e := (hV.self_of_nhds.1.continuousAt.tendsto).comp tm
    rw [hV₀] at e
    exact e
  have ta : Tendsto a (𝓝 0) (𝓝 0) :=
    (tendsto_id.prodMk_nhds (tendsto_const_nhds (x:=(0:ℂ)))).prodMk_nhds tv
  have tk : Tendsto (fun r => shiftConstant r (Q (a r))) (𝓝 0) (𝓝 0) := by
    have tq := (hQ.self_of_nhds.1.continuousAt.tendsto).comp ta
    have ts := ((ContinuousMap.evalCLM (M := Vec d) ℝ atZero).continuous.tendsto _).comp
      ((vectorSol.continuous.tendsto _).comp tq)
    have tc := (constMap.continuous.tendsto _).comp ts
    have e := (((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow 2).smul tc).neg
    have e₀ : -((0:ℝ)^2 • constMap (fullSol (Q 0) 0)) = (0:Maps d) := by
      ext z i
      change -((0:ℝ)^2 • fullSol (Q 0) 0 i) = 0
      simp
    rw [← e₀]
    exact e
  have tb : Tendsto b (𝓝 0) (𝓝 0) :=
    (tendsto_id.prodMk_nhds (tendsto_const_nhds (x:=(0:ℂ)))).prodMk_nhds tk
  have good := (tm.eventually hV).and
    ((ta.eventually hQ.eventually_nhds).and
      ((ta.eventually hu.eventually_nhds).and (tb.eventually hU.eventually_nhds)))
  obtain ⟨r,⟨hr,hq,hu',hU'⟩,hne⟩ := (good.filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)) |>.and
    self_mem_nhdsWithin).exists
  let q := Q (a r)
  have hv : v r = r^2 • normalizedSol q := by
    have eh : v r = (0:Maps d) + r^2 • normalizedSol q := hr.2
    rwa [zero_add] at eh
  refine ⟨r^2,q,pow_ne_zero 2 (show r ≠ 0 from hne),?_,?_⟩
  · refine smoothTranslated Q r (v r) hv (fun z w => F (p+r^2 • z,y+w)) ?_ U hu'
      (hU'.mono fun _ he => he.1)
    filter_upwards [hq] with x hx he
    intro z
    rw [hx.2,he]
  · intro z
    have ev : r^2 • (fullSol q z.val - fullSol q 0) = v r z :=
      (congrArg (fun w : Maps d => w z) hv).symm
    dsimp only
    rw [ev]
    simpa only [q,a,displaced,add_zero] using hq.self_of_nhds.2 z


end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
