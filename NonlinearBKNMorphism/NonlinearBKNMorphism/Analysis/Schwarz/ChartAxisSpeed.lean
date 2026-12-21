import NonlinearBKNMorphism.Analysis.Schwarz.DistanceSupport
import NonlinearBKNMorphism.Analysis.Schwarz.RawPathEnergy

/-! # Distance bounds along the axes of a unitary chart

In a fixed chart, continuity bounds the metric speed of a unit vector
by two near the center. Integrating over the segment from the origin
to a signed parameter gives the estimate on both sides of zero.
-/

noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete

namespace NonlinearBKNMorphism.Schwarz

theorem eventually_dist_chartLine_le
    {M E : Type*} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hd : letI := metricENorm g
          ∀ x y : M, edist x y = riemannianEDist 𝓘(ℝ,E) x y)
    (q : M) (v : E) (hu : g q v v = 1)
    (hg : ∀ x ∈ (chartAt E q).target, ContinuousAt (metricInChart g q) x) :
    ∀ᶠ t in 𝓝 (0:ℝ), dist q (chartLine q v t) ≤ 2 * |t| := by
  let e := chartAt E q
  let G := metricInChart g q
  let u := fun t : ℝ => e q + t • v
  have hq : q ∈ e.source := mem_chart_source E q
  have h₀ : u 0 = e q := by simp [u]
  have hu₀ : u 0 ∈ e.target := h₀.symm ▸ e.map_source hq
  have hc : Continuous u := by unfold u; fun_prop
  have hG : ContinuousAt (fun t => G (u t) v v) 0 :=
    (((hg _ hu₀).comp (hc.continuousAt (x := 0))).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  have he : G (u 0) v v = 1 := by
    unfold G
    rw [h₀]
    unfold e
    rw [metricInChart_apply g (mem_chart_source E q), tangentCoordChange_self (mem_extChartAt_source q), hu]
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), u t ∈ e.target ∧ G (u t) v v ∈ Ioo (0:ℝ) 4 :=
    ((hc.continuousAt (x := 0)).eventually (e.open_target.eventually_mem hu₀)).and
      (hG.eventually (isOpen_Ioo.eventually_mem (by
        change G (u 0) v v ∈ Ioo (0:ℝ) 4
        rw [he]
        constructor <;> norm_num)))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp ha
  refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩
  intro t ht
  let c := fun s : ℝ => u (s*t)
  have hm : ContDiff ℝ ∞ c := by unfold c u; fun_prop
  have hdc (s : ℝ) : deriv c s = t • v := by
    simpa [c,u] using ((((hasDerivAt_id' s).mul_const t).smul_const v).const_add (e q)).deriv
  have hcs (s) (hs : s ∈ Icc (0:ℝ) 1) : c s ∈ e.target ∧ G (c s) v v ∈ Ioo (0:ℝ) 4 := by
    apply @hδ' (s*t)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hs.1]
    rw [Real.dist_eq, sub_zero] at ht
    exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt ht
  have hs (s : ℝ) : G (c s) (deriv c s) (deriv c s) = t^2 * G (c s) v v := by
    simp only [hdc, map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  have h1 : c 1 = u t := by simp [c]
  have hct : u t ∈ e.target := (hδ' ht).1
  have hce : chartAt E q (chartLine q v t) = u t := e.right_inv hct
  have hb := path_energy_bound g hd q (q := q) (r := chartLine q v t)
    (a := 0) (b := 1) (c := c) (by simp [c, u, e]) (h1.trans hce.symm) hq
    (e.map_target hct) zero_lt_one (fun s h => by
      obtain ⟨hs₁,hs₂⟩ := hcs s h
      refine ⟨hm.contDiffAt,hs₁,?_,hg _ hs₁⟩
      exact (mul_nonneg (sq_nonneg t) hs₂.1.le).trans_eq (hs s).symm)
  change dist q (chartLine q v t)^2 ≤
    (1 - 0) * ∫ s in (0:ℝ)..1, G (c s) (deriv c s) (deriv c s) at hb
  simp only [sub_zero, one_mul, hs] at hb
  have hi : ContinuousOn (fun s => t^2 * G (c s) v v) (Icc (0:ℝ) 1) := by
    intro s h
    have hx := (hg _ (hcs s h).1).comp (hm.continuous.continuousAt (x := s))
    exact (continuousAt_const.mul ((hx.clm_apply continuousAt_const).clm_apply
      continuousAt_const)).continuousWithinAt
  have hle : (∫ s in (0:ℝ)..1, t^2 * G (c s) v v) ≤ ∫ _ in (0:ℝ)..1, t^2 * 4 := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi.integrableOn_Icc)
      intervalIntegrable_const
    intro s h
    exact mul_le_mul_of_nonneg_left (hcs s h).2.2.le (sq_nonneg t)
  refine le_of_sq_le_sq ((hb.trans hle).trans_eq ?_) (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_pow, sq_abs]
  ring

open Bochner

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B) ∞ S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [T3Space S] [ConnectedSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- Both the real and imaginary axes have unit speed at their common center. -/
theorem hermitian_axis_speed :
    letI := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
    ∀ q i, ∀ᶠ t in 𝓝 (0:ℝ), dist q (axis (unitaryFrame Ω hΩ) q i t) ≤ 2 * |t| := by
  let _ := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
  intro q i
  let e := unitaryFrame Ω hΩ q
  let j : Fin (Module.finrank ℂ B) ⊕ Fin (Module.finrank ℂ B) :=
    if i.2 then Sum.inr i.1 else Sum.inl i.1
  have hu : (baseComplex B S).realForm Ω q (realFrame e j) (realFrame e j) = 1 := by
    exact (unitaryFrame_spec Ω hΩ q j j).trans (ite_eq_left rfl)
  have he : (if i.2 then Complex.I • e i.1 else e i.1) = realFrame e j := by
    cases h : i.2 <;> simp [realFrame, j, h]
  unfold axis
  unfold e at he
  rw [he]
  exact eventually_dist_chartLine_le _ (hermitian_edist hΩ (Subfibrations.continuous_complexJ B S))
    q _ hu (fun _ hx => (metricInChart_raw_smooth Ω hΩ q hx).continuousAt)

/-- For a complete Hermitian metric the distance trace bound suffices
for the Omori–Yau principle in its pointwise unitary frame. -/
theorem omoriYau_of_hermitian_trace
    (hc : hΩ.Complete (Subfibrations.continuous_complexJ B S)) {A : ℝ}
    (ht : letI := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
          DistanceTraceBound (unitaryFrame Ω hΩ) A) :
    OmoriYau (unitaryFrame Ω hΩ) := by
  let _ := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
  let _ : ProperSpace S :=
    (hermitian_hopf_rinow hΩ (Subfibrations.continuous_complexJ B S) hc).1
  exact omoriYau_of_distanceTrace (unitaryFrame Ω hΩ) (hermitian_axis_speed Ω hΩ) ht

end NonlinearBKNMorphism.Schwarz
