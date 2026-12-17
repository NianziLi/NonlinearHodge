import ComplexFiberBundle.Geometry.HodgeVariation.DiskNonlinearSource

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

def translated (u : ℂ → Vec d) (hu : Continuous u) (t : ℂ) : Maps d :=
  ⟨fun z => u (z.val+t),hu.comp (continuous_subtype_val.add continuous_const)⟩

theorem translated_continuous {u : ℂ → Vec d} (hu : Continuous u) :
    Continuous (translated u hu) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hu.comp (continuous_snd.subtype_val.add continuous_fst)

def displaced (r : ℝ) (u : Maps d) : Params (Maps d) := ((r,0),u)

def shiftConstant (r : ℝ) (q : Maps d) : Maps d :=
  -(r^2 • constMap (fullSol q 0))

/-- Recover interior smoothness using translation of the whole-plane
integral. Although translations on continuous maps need not be
differentiable, the translated solution is the unique local branch of
a smooth implicit equation. -/
theorem smoothTranslated
    (Q : Params (Maps d) → Maps d) (r : ℝ) (v : Maps d)
    (hv : v = r^2 • normalizedSol (Q (displaced r v)))
    (F : ℂ → Vec d → Vec d)
    (hQ : ∀ᶠ x in 𝓝 (displaced r v), x.1.1 = r → ∀ z : ↥Disk,
      Q x z = smallCut (z.val + x.1.2) • F (z.val+x.1.2) (x.2 z))
    (U : Params (Maps d) → Maps d)
    (hu : ∀ᶠ x in 𝓝 (displaced r v), U (x.1,x.2 - x.1.1^2 • vectorSol (Q x)) = x.2)
    (hU : ∀ᶠ x in 𝓝 (displaced r (shiftConstant r (Q (displaced r v)))),
      ContDiffAt ℝ ∞ U x) :
    let q := Q (displaced r v)
    ∀ᶠ z in 𝓝 (0:ℂ), ContDiffAt ℝ ∞ (fun w => r^2 • (fullSol q w - fullSol q 0)) z := by
  intro q
  let u := fun w => r^2 • (fullSol q w - fullSol q 0)
  have cu : Continuous u :=
    by unfold u; have := fullSol_continuous q; fun_prop
  have ev (z : ↥Disk) : u z.val = v z :=
    (congrArg (fun a : Maps d => a z) hv).symm
  let a := fun t : ℂ => ((r,t),translated u cu t)
  have a₀ : a 0 = displaced r v := by
    refine Prod.ext rfl ?_
    ext1 z
    change u (z.val+0) = v z
    rw [add_zero,ev]
  have ta : Tendsto a (𝓝 0) (𝓝 (displaced r v)) := by
    rw [← a₀]
    exact ((continuous_const.prodMk continuous_id).prodMk (translated_continuous cu)).tendsto _
  let b := fun t : ℂ => ((r,t),shiftConstant r q)
  have cb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have hq (z : ↥Disk) : q z = smallCut z.val • F z.val (u z.val) := by
    rw [ev]
    simpa only [displaced,add_zero,q] using hQ.self_of_nhds rfl z
  let read := ContinuousMap.evalCLM (M := Vec d) ℝ atZero
  have eq : u =ᶠ[𝓝 0] read ∘ U ∘ b := by
    filter_upwards [ta.eventually hQ,ta.eventually hu,
      (show ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < 1/4 from by
        simpa only [mem_ball_zero_iff] using
          (show ∀ᶠ t : ℂ in 𝓝 0, t ∈ ball (0 : ℂ) (1/4) from ball_mem_nhds _ (by positivity : (0:ℝ) < 1/4)))]
      with t hqt het ht
    have hsol := vectorSol_translate (v := Q (a t)) (fun w => F w (u w)) ht hq (hqt rfl)
    have he : ((a t).1,(a t).2 - (a t).1.1^2 • vectorSol (Q (a t))) = b t := by
      refine Prod.ext rfl ?_
      ext1 z
      change u (z.val+t) - r^2 • vectorSol (Q (a t)) z = -(r^2 • fullSol q 0)
      rw [hsol]
      simp only [u,smul_sub]
      abel
    rw [he] at het
    change u t = read (U (b t))
    rw [het]
    change u t = u (0+t)
    rw [zero_add]
  have hU₀ : ∀ᶠ x in 𝓝 (b 0), ContDiffAt ℝ ∞ U x := hU
  filter_upwards [eq.eventuallyEq_nhds,cb.continuous.continuousAt.eventually hU₀] with t h₁ h₂
  exact (read.contDiff.contDiffAt.comp t (h₂.comp t cb.contDiffAt)).congr_of_eventuallyEq h₁

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
