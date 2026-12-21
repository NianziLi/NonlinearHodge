import NonlinearBKNMorphism.Analysis.Schwarz.WeakGradientDistance
import Batteries.Tactic.OpenPrivate

/-! # Path energy bounds for the squared Riemannian distance -/

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete

namespace NonlinearBKNMorphism.Schwarz

open private chart_energy from NonlinearBKNMorphism.Analysis.Schwarz.WeakGradientDistance

private theorem energy_sqrt_bound {a b z : ℝ} (hab : a < b) (hz : 0 ≤ z)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (h : z ≤ ∫ t in a..b, Real.sqrt (f t)) :
    z ^ 2 ≤ (b - a) * ∫ t in a..b, f t := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hf.integrableOn_Icc
  have hj : IntervalIntegrable (fun t => Real.sqrt (f t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hf.sqrt.integrableOn_Icc
  have hp : (∫ t in a..b, (2*z*(b-a)) * Real.sqrt (f t)) ≤
      ∫ t in a..b, (b-a)^2 * f t + z^2 := by
    apply intervalIntegral.integral_mono_on hab.le (hj.const_mul _)
      ((hi.const_mul _).add intervalIntegrable_const)
    intro t ht
    have hs := sq_nonneg ((b-a) * Real.sqrt (f t) - z)
    rw [sub_sq, mul_pow, Real.sq_sqrt (hn t ht)] at hs
    nlinarith only [hs]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hp
  have hz' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*z*(b-a) by positivity)
  apply le_of_mul_le_mul_left _ hba
  nlinarith only [hz'.trans hp]

variable {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- An arbitrary parametrization in a chart bounds the squared distance by its
energy times the duration. No minimizing property is assumed for the path. -/
theorem path_energy_bound (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hd : letI := metricENorm g
          ∀ x y : M, edist x y = riemannianEDist 𝓘(ℝ,E) x y)
    (p : M) {q r : M} {a b : ℝ} {c : ℝ → E} (hc0 : c a = chartAt E p q)
    (hc1 : c b = chartAt E p r) (hq : q ∈ (chartAt E p).source)
    (hr : r ∈ (chartAt E p).source) (hab : a < b)
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t ∧ c t ∈ (chartAt E p).target ∧
      0 ≤ metricInChart g p (c t) (deriv c t) (deriv c t) ∧
      ContinuousAt (metricInChart g p) (c t)) :
    dist q r ^ 2 ≤ (b - a) * ∫ t in a..b, metricInChart g p (c t) (deriv c t) (deriv c t) := by
  let := metricENorm g
  have : ∀ y : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,E) y) := metricSMul g
  let e := chartAt E p
  let γ := e.symm ∘ c
  let f := fun t => metricInChart g p (c t) (deriv c t) (deriv c t)
  have h0 : γ a = q := by
    rw [show γ a = e.symm (c a) from rfl, hc0]
    exact e.left_inv hq
  have h1 : γ b = r := by
    rw [show γ b = e.symm (c b) from rfl, hc1]
    exact e.left_inv hr
  have hγ (t) (ht : t ∈ Icc a b) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ t := by
    have h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e.symm e.target := contMDiffOn_chart_symm
    exact (h.contMDiffAt (e.open_target.mem_nhds (hc t ht).2.1)).comp t
      (contMDiffAt_iff_contDiffAt.mpr ((hc t ht).1.of_le (by simp)))
  have hf : ContinuousOn f (Icc a b) := by
    intro t ht
    obtain ⟨hc',_,_,hg'⟩ := hc t ht
    have hd' := (hc'.derivWithin (m := 0) (by simp)).continuousAt
    exact (((hg'.comp hc'.continuousAt).clm_apply hd').clm_apply hd').continuousWithinAt
  refine energy_sqrt_bound hab dist_nonneg f hf (fun t ht => (hc t ht).2.2.1) ?_
  rw [intervalIntegral.integral_of_le hab.le, restrict_Ioc_eq_restrict_Icc]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => Real.sqrt_nonneg _))).mp
  rw [← edist_dist, hd, ofReal_integral_eq_lintegral_ofReal hf.sqrt.integrableOn_Icc
    (Eventually.of_forall (fun _ => Real.sqrt_nonneg _))]
  have hm : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ (Icc a b) :=
    fun t ht => (hγ t ht).contMDiffWithinAt
  refine (riemannianEDist_le_pathELength hm h0 h1 hab.le).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hs : γ t ∈ e.source := e.map_target (hc t ht).2.1
  have heq : e ∘ γ =ᶠ[𝓝 t] c := by
    filter_upwards [(hc t ht).1.continuousAt.eventually
      (e.open_target.eventually_mem (hc t ht).2.1)] with s hs
    exact e.right_inv hs
  have hu := chart_energy g p (hγ t ht) hs
  dsimp only at hu
  rw [show chartAt E p (γ t) = c t from heq.eq_of_nhds, heq.deriv_eq] at hu
  exact le_of_eq (congrArg (fun u => ENNReal.ofReal (Real.sqrt u)) hu.symm)

end NonlinearBKNMorphism.Schwarz
