import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedProjection
import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchConstruction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Centered coordinates for the modified lattice

The new parameter has nonzero derivative and makes the projected
logarithm equal to the one defining the Poincaré multipliers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Branched

open Set Filter Examples DegreeChange Complex Polarized.Jumping
open scoped ContDiff Manifold Topology Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
set_option maxHeartbeats 1100000

def logParameter (s : ℂ) : ℂ :=
  log ((1 + I * s) / (1 - I * s)) / (2 * Real.pi * I)

theorem logParameter_regular :
    AnalyticAt ℂ logParameter 0 ∧ deriv logParameter 0 ≠ 0 := by
  let r (s : ℂ) := (1 + I * s) / (1 - I * s)
  have hr : AnalyticAt ℂ r 0 := by unfold r; fun_prop (disch := simp)
  have hs : r 0 ∈ slitPlane := by simp [r]
  refine ⟨(hr.clog hs).div_const,?_⟩
  have hd : HasDerivAt r (2*I) 0 := by
    have h := (hasDerivAt_id' (0:ℂ)).const_mul I
    convert (h.const_add 1).div (h.const_sub 1) (by simp) using 1
    simp
    ring
  have ht := ((hd.clog hs).div_const (2 * (Real.pi : ℂ) * I)).deriv
  unfold logParameter
  rw [ht]
  simp [r,Real.pi_ne_zero]

theorem root_parameter :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧ deriv p 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), p t ^ 2 = Poincare.branch t := by
  obtain ⟨ha,hb⟩ := logParameter_regular
  obtain ⟨h,hh,h₀,he⟩ := analytic_root_nonzero (ha.dslope 0) (by rwa [dslope_same])
  have hz : logParameter 0 = 0 := by simp [logParameter]
  let q (t : ℂ) := t^2
  have hq : AnalyticAt ℂ q 0 := analyticAt_id.pow 2
  have hq₀ : q 0 = 0 := by simp [q]
  have hk : AnalyticAt ℂ (fun t => h (q t)) 0 :=
    (show AnalyticAt ℂ h (q 0) by rwa [hq₀]).comp hq
  refine ⟨fun t => t * h (q t),analyticAt_id.mul hk,zero_mul _,?_,?_⟩
  · have h₁ := ((hasDerivAt_id' (0:ℂ)).mul hk.differentiableAt.hasDerivAt).deriv
    erw [h₁]
    simpa [hq₀] using h₀
  · have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa only [hq₀] using hq.continuousAt.tendsto
    filter_upwards [ht.eventually he] with t ht'
    rw [mul_pow,ht']
    have h₁ := sub_smul_dslope_of_zero hz (q t)
    rw [sub_zero,smul_eq_mul] at h₁
    exact h₁

theorem parameter_chart :
    ∃ d : OpenPartialHomeomorph ℂ ℂ, 0 ∈ d.source ∧ d 0 = 0 ∧
      ContMDiffOn J J ∞ d d.source ∧ ContMDiffOn J J ∞ d.symm d.target ∧
        ∀ᶠ t in 𝓝 (0:ℂ), d t ^ 2 = Poincare.branch t := by
  obtain ⟨p,hp,h₀,hn,he⟩ := root_parameter
  let U := {x | AnalyticAt ℂ p x}
  obtain ⟨e,hs,ep⟩ := local_chart (U := U) (f := p) (fun _ h => h)
    (x := 0) ⟨hp,hn⟩
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp
    (hp.eventually_analyticAt.and (hp.deriv.continuousAt.eventually_ne hn))
  let d := e.restrOpen W ho
  have h : ⇑d = p := ep
  have hd (z : ℂ) (hz : z ∈ d.source) : AnalyticAt ℂ d z ∧ deriv d z ≠ 0 := by
    rw [h]
    exact hW hz.2
  refine ⟨d,⟨hs,hw⟩,by rw [h,h₀],?_,?_,by rwa [h]⟩
  · exact fun z hz => (contMDiffAt_iff_contDiffAt.mpr
      (hd z hz).1.contDiffAt).contMDiffWithinAt
  · intro z hz
    obtain ⟨hd',hn'⟩ := hd _ (d.map_target hz)
    have hf := hd'.hasStrictDerivAt.hasStrictFDerivAt_equiv hn'
    exact (contMDiffAt_iff_contDiffAt.mpr
      (d.contDiffAt_symm hz hf.hasFDerivAt hd'.contDiffAt)).contMDiffWithinAt

theorem multiplier_chart : ∃ (e : OpenPartialHomeomorph Curve ℂ) (b₀ : ℂ), 0 ∈ e.target ∧
    ContMDiffOn J J ∞ e e.source ∧ ContMDiffOn J J ∞ e.symm e.target ∧
    ∀ᶠ t in 𝓝 (0:ℂ), b (e.symm t) = Square.π (b₀ + Poincare.branch t) := by
  obtain ⟨e,z,hz,h₁,h₂,h⟩ := branch_chart
  obtain ⟨d,hd,h₀,hd₁,hd₂,hg⟩ := parameter_chart
  refine ⟨e.trans d.symm,z,⟨hd,show d 0 ∈ e.target by rwa [h₀]⟩,?_,?_,?_⟩
  · exact hd₂.comp (h₁.mono (fun _ h => h.1)) (fun _ h => h.2)
  · exact h₂.comp (hd₁.mono (fun _ h => h.1)) (fun _ h => h.2)
  · have ht : Tendsto d (𝓝 0) (𝓝 0) := by
      simpa only [h₀] using (d.continuousAt hd).tendsto
    filter_upwards [ht.eventually h,hg] with t he ht'
    change b (e.symm (d t)) = _
    rw [he,ht']

/-- The modified Poincaré family has the required compact parameter curve. -/
theorem branch_exists : Nonempty (Ruled.Branch Curve) :=
  Ruled.Branch.of_local b b_local_on multiplier_chart

def branch : Ruled.Branch Curve := Classical.choice branch_exists

end NonlinearBKNMorphism.Branched
