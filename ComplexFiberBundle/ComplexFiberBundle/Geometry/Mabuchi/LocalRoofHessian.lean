import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofHessianData
import ComplexFiberBundle.Geometry.Mabuchi.RoofHessian
import ComplexFiberBundle.Geometry.Mabuchi.RoofLiftContradiction

noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff NNReal
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic (alex_local_ae alex_symm roof_semipositive roof_contact_upper roof_lift_test)
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H f u v : E → ℝ} {x z : E} {r : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem envelope_hessian_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (hA : ContinuousOn A (ball x (4*r))) (hf : Candidate A H x r f)
    (hreg : ∀ z ∈ ball x (3*r), ∃ V, ∃ L : ℝ≥0, IsOpen V ∧ z ∈ V ∧ V ⊆ ball x (3*r) ∧
      DifferentiableOn ℝ (envelope A H x r) V ∧ LipschitzOnWith L (fderiv ℝ (envelope A H x r)) V)
    (hH : ∀ z ∈ ball x r, H z = min (u z) (v z))
    (hu : ContDiffOn ℝ ∞ u (ball x (3*r))) (hv : ContDiffOn ℝ ∞ v (ball x (3*r))) :
    ∀ᵐ z ∂μ, z ∈ ball x (3*r) → HessianLaw A H x r u v z := by
  filter_upwards [alex_local_ae μ hreg] with z h
  intro hz
  have hx := h hz
  obtain ⟨V,_,hV,hzV,hsub,hd,_⟩ := hreg z hz
  have hr : 0 < r := by linarith [show 0 ≤ dist z x from dist_nonneg,mem_ball.mp hz]
  have hi : V ⊆ ball x (4*r) := hsub.trans (ball_subset_ball (by linarith))
  have hA' := hA.continuousAt (isOpen_ball.mem_nhds (hi hzV))
  have hD := hV.mem_nhds hzV
  have hle (hz' : z ∈ ball x r) :
      ∀ᶠ y in 𝓝 z, envelope A H x r y ≤ u y ∧ envelope A H x r y ≤ v y := by
    filter_upwards [isOpen_ball.mem_nhds hz',hD] with y hy hy'
    have he := envelope_le hf (hi hy')
    rw [hH y hy] at he
    exact le_min_iff.mp he
  refine ⟨hx,alex_symm hD hd hx,roof_semipositive hD hd hx hA' ?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨g,hg,hb'⟩ := exists_candidate_gt hf hb
    exact ⟨g,hb',hg.smooth.mono hi,fun y hy => ⟨hg.le_envelope (hi hy),hg.strict _ (hi hy)⟩⟩
  · intro hz' hlt hpos
    have hh : ContinuousAt H z := by
      have hm : ContinuousAt (fun y => min (u y) (v y)) z :=
        (hu.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).min
        (hv.continuousOn.continuousAt (isOpen_ball.mem_nhds hz))
      apply hm.congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hz'] with y hy
      exact hH y hy
    rw [← hH z hz'] at hlt
    obtain ⟨s,q,hs,hc,hq,hzq,hpos',hbd⟩ := roof_lift_test hD hA' hd hx hh hlt hpos
    exact no_lift hf hs (hc.trans hi) hq hzq hpos' hbd
  · intro hz' e
    exact roof_contact_upper hD hd hx ((hu.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp))
      ((hle hz').mono fun _ hy => hy.1) e
  · intro hz' e
    exact roof_contact_upper hD hd hx ((hv.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp))
      ((hle hz').mono fun _ hy => hy.2) e

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
