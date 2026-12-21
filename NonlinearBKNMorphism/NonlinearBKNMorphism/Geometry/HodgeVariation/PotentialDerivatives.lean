import NonlinearBKNMorphism.Geometry.HodgeVariation.LineCurvatureOperators
import NonlinearBKNMorphism.Geometry.HodgeVariation.HiggsHamiltonianDescent
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private barSmooth barComp scalarBar_value barOfDiff barEq from
  NonlinearBKNMorphism.Geometry.HodgeVariation.HiggsHamiltonianDescent

variable {f g : ℂ → ℝ} {z : ℂ}

theorem smooth_del (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (del f) z := by
  have h : ContDiffAt ℝ ∞ (fun t => (f t : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hf
  exact Complex.conjCLE.contDiff.contDiffAt.comp z (barSmooth h)

theorem smooth_lap (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (lap f) z :=
  barSmooth (smooth_del hf)

private theorem bar_add {u v : ℂ → ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    delBar (fun w => u w + v w) z = delBar u z + delBar v z := by
  unfold delBar
  rw [fderiv_fun_add hu hv]
  simp only [add_apply]
  ring

private theorem bar_const_mul (c : ℂ) {u : ℂ → ℂ} (hu : DifferentiableAt ℝ u z) :
    delBar (fun w => c * u w) z = c * delBar u z := by
  have h := scalarBar_value
    ((ScalarBar.ofHol (differentiableAt_const c)).mul (barOfDiff hu))
  simpa only [zero_mul,zero_add,add_zero] using h

theorem lap_add (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w)
    (hg : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ g w) :
    lap (fun w => f w + g w) z = lap f z + lap g z := by
  have h : del (fun w => f w + g w) =ᶠ[𝓝 z] (fun w => del f w + del g w) := by
    filter_upwards [hf,hg] with w hw hw'
    have d₁ : DifferentiableAt ℝ (fun t => (f t : ℂ)) w :=
      Complex.ofRealCLM.differentiableAt.comp w (hw.differentiableAt (by simp))
    have d₂ : DifferentiableAt ℝ (fun t => (g t : ℂ)) w :=
      Complex.ofRealCLM.differentiableAt.comp w (hw'.differentiableAt (by simp))
    simp only [del,Complex.ofReal_add,bar_add d₁ d₂,map_add]
  exact (barEq h).trans (bar_add ((smooth_del hf.self_of_nhds).differentiableAt (by simp))
    ((smooth_del hg.self_of_nhds).differentiableAt (by simp)))

theorem lap_const_mul (r : ℝ) (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) :
    lap (fun w => r * f w) z = (r : ℂ) * lap f z := by
  have h : del (fun w => r * f w) =ᶠ[𝓝 z] (fun w => (r : ℂ) * del f w) := by
    filter_upwards [hf] with w hw
    have d₁ : DifferentiableAt ℝ (fun t => (f t : ℂ)) w :=
      Complex.ofRealCLM.differentiableAt.comp w (hw.differentiableAt (by simp))
    simp only [del,Complex.ofReal_mul,bar_const_mul _ d₁,map_mul,Complex.conj_ofReal]
  exact (barEq h).trans (bar_const_mul _ ((smooth_del hf.self_of_nhds).differentiableAt (by simp)))

theorem lap_const (r : ℝ) (z : ℂ) : lap (fun _ => r) z = 0 := by
  have h : del (fun _ => r) = fun _ => 0 := by ext1 w; simp [del,delBar]
  rw [lap,h]; simp [delBar]

theorem del_change {t : ℂ → ℂ} (ht : DifferentiableAt ℂ t z)
    (hf : ContDiffAt ℝ ∞ f (t z)) :
    del (f ∘ t) z = deriv t z * del f (t z) := by
  have hd : DifferentiableAt ℝ (fun y => (f y : ℂ)) (t z) :=
    Complex.ofRealCLM.differentiableAt.comp _ (hf.differentiableAt (by simp))
  unfold del
  change conj (delBar ((fun y => (f y : ℂ)) ∘ t) z) = _
  rw [barComp ht hd,map_mul,starRingEnd_self_apply]

theorem lap_change {t : ℂ → ℂ} (ht : AnalyticAt ℂ t z)
    (hf : ∀ᶠ w in 𝓝 (t z), ContDiffAt ℝ ∞ f w) :
    lap (f ∘ t) z = (deriv t z * conj (deriv t z)) * lap f (t z) := by
  have h : del (f ∘ t) =ᶠ[𝓝 z] fun y => deriv t y * (del f ∘ t) y := by
    filter_upwards [ht.eventually_analyticAt,ht.continuousAt.eventually hf] with y hy hy'
    exact del_change hy.differentiableAt hy'
  have hg := (smooth_del hf.self_of_nhds).differentiableAt (by simp)
  have hcomp := hg.comp z (ht.differentiableAt.restrictScalars ℝ)
  have hp := scalarBar_value ((ScalarBar.ofHol ht.deriv.differentiableAt).mul (barOfDiff hcomp))
  rw [zero_mul,add_zero,barComp ht.differentiableAt hg,← mul_assoc] at hp
  exact (barEq h).trans hp

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
end
