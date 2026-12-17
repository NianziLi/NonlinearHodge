import Mathlib

noncomputable section
open Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A first derivative near the origin and its derivative at the origin. -/
structure LineJet (f D : ℝ → ℝ) (a : ℝ) : Prop where
  first : ∀ᶠ t in 𝓝 0, HasDerivAt f (D t) t
  second : HasDerivAt D a 0

namespace LineJet

variable {f g D H : ℝ → ℝ} {a b : ℝ}

theorem add (hf : LineJet f D a) (hg : LineJet g H b) :
    LineJet (fun t => f t + g t) (fun t => D t + H t) (a+b) :=
  ⟨(hf.first.and hg.first).mono fun _ h => h.1.add h.2, hf.second.add hg.second⟩

theorem const_mul (hf : LineJet f D a) (p : ℝ) :
    LineJet (fun t => p * f t) (fun t => p * D t) (p * a) :=
  ⟨hf.first.mono fun _ h => h.const_mul p,hf.second.const_mul p⟩

theorem exp (hf : LineJet f D a) :
    LineJet (fun t => Real.exp (f t)) (fun t => Real.exp (f t) * D t)
      (Real.exp (f 0) * D 0 * D 0 + Real.exp (f 0) * a) :=
  ⟨hf.first.mono fun _ h => h.exp, hf.first.self_of_nhds.exp.mul hf.second⟩

theorem unique (hf : LineJet f D a) (hg : LineJet g H b) (he : f =ᶠ[𝓝 0] g) :
    D 0 = H 0 ∧ a = b := by
  have h : D =ᶠ[𝓝 0] H := by
    filter_upwards [hf.first,hg.first,he.eventuallyEq_nhds] with t ht hu hv
    exact ht.unique (hu.congr_of_eventuallyEq hv)
  exact ⟨h.eq_of_nhds,hf.second.unique (hg.second.congr_of_eventuallyEq h)⟩

theorem along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {c : E} (hf : ContDiffAt ℝ 2 F c) (v : E) :
    LineJet (fun t : ℝ => F (c + t • v)) (fun t : ℝ => fderiv ℝ F (c + t • v) v)
      (fderiv ℝ (fderiv ℝ F) c v v) := by
  let l := fun t : ℝ => c + t • v
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add c
  have h₀ : l 0 = c := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 c) := h₀ ▸ (hl 0).continuousAt.tendsto
  constructor
  · filter_upwards [ht.eventually (hf.eventually (by simp))] with t h
    exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)
  · have hd : DifferentiableAt ℝ (fderiv ℝ F) (l 0) := by
      rw [h₀]
      exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have he := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.hasFDerivAt.comp_hasDerivAt 0 (hl 0))
    rw [h₀] at he
    exact he

/-- The real logarithm along a complex affine line is the real part of a
holomorphic logarithm near the base point. -/
theorem log_affine (a : ℂ) :
    LineJet (fun t : ℝ => Real.log ‖1 + (t : ℂ) * a‖)
      (fun t : ℝ => (a / (1 + (t : ℂ) * a)).re) (-(a ^ 2)).re := by
  have h (z : ℂ) : HasDerivAt (fun y => 1 + y * a) a z := by
    simpa only [one_mul] using ((hasDerivAt_id' z).mul_const a).const_add 1
  constructor
  · have hc : Continuous (fun t : ℝ => 1 + (t : ℂ) * a) := by fun_prop
    have hs : 1 + ((0 : ℝ) : ℂ) * a ∈ Complex.slitPlane := by simp
    filter_upwards [hc.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hs)]
      with t ht
    simpa only [Complex.log_re] using ((h (t : ℂ)).clog ht).real_of_complex (z := t)
  · have ht := (hasDerivAt_const (((0 : ℝ) : ℂ)) a).div (h ((0 : ℝ) : ℂ)) (by simp)
    simpa [sq] using ht.real_of_complex
end LineJet

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
