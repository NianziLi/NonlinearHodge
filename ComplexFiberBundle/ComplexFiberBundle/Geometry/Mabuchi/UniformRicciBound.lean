import ComplexFiberBundle.Geometry.Mabuchi.PositiveRicciPerturbation

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {A Ω : Forms n Y}

/-- With the scalar curvature convention used here the trace of the metric
against itself is its complex dimension. -/
theorem traceA_self (hA : Kahler A) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    traceA (A c z) (A c z) = (n : ℝ) := by
  obtain ⟨e,_,he⟩ := smoothAdaptedChartFrame hA c
  have hf := he z hz
  rw [traceA,contraction_formula hA c hz _ ((hA.1 c).2.2 z hz).1 hf]
  simp [hf.1]

/-- A semipositive alternating form has nonnegative trace. -/
theorem traceA_nonneg_of_semipos (hA : Kahler A)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) {B : Bilinear n} (hb : ∀ v, B v v = 0)
    (hp : ∀ w, 0 ≤ B w (J n w)) : 0 ≤ traceA (A c z) B := by
  obtain ⟨e,_,he⟩ := smoothAdaptedChartFrame hA c
  rw [traceA,contraction_formula hA c hz _ hb (he z hz)]
  exact Finset.sum_nonneg fun i _ => hp (e z i)

theorem traceA_nonneg (hA : Kahler A) (hΩ : Kahler Ω)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    0 ≤ traceA (A c z) (Ω c z) := by
  have hp := (hΩ.1 c).2.2 z hz
  refine traceA_nonneg_of_semipos hA c hz hp.1 fun w => ?_
  by_cases h : w = 0
  · simp [h]
  · exact (hp.2.2.1 _ h).le

/-- A bound on all complex lines controls the contraction against any
Kähler metric, with the same constant. -/
theorem abs_traceA_le (hA : Kahler A) (hΩ : Kahler Ω)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) {B : Bilinear n} (hb : ∀ v, B v v = 0)
    {K : ℝ} (h : ∀ w, |B w (J n w)| ≤ K * Ω c z w (J n w)) :
    |traceA (A c z) B| ≤ K * traceA (A c z) (Ω c z) := by
  obtain ⟨e,_,he⟩ := smoothAdaptedChartFrame hA c
  rw [traceA,traceA,contraction_formula hA c hz _ hb (he z hz),
    contraction_formula hA c hz _ ((hΩ.1 c).2.2 z hz).1 (he z hz),Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h (e z i))

variable [BorelSpace Y] [CompactSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- A fixed metric bounds its Ricci form from both sides, uniformly in
the patch. The same bound works for traces with respect to every Kähler
metric. The sign of the logarithmic density Hessian is opposite to Ricci. -/
theorem uniform_ricci_bound (hΩ : Kahler Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      (∀ w, |curv (logDens (Ω c)) z w (J n w)| ≤ K * Ω c z w (J n w)) ∧
      ∀ {A : Forms n Y}, Kahler A →
        |traceA (A c z) (curv (logDens (Ω c)) z)| ≤ K * traceA (A c z) (Ω c z) := by
  have hp := ricciLine_near_zero hΩ
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  have hm : ∀ᶠ t : ℝ in 𝓝 0, Kahler (Ω + (-t) • ricciForm Ω) := hneg.eventually hp
  obtain ⟨ε,hε,hp',hm'⟩ := (eventually_mem_nhdsWithin.and
    ((hp.and hm).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  change 0 < ε at hε
  refine ⟨ε⁻¹,inv_pos.mpr hε,fun c z hz => ?_⟩
  have hline (w : Coord n) :
      |curv (logDens (Ω c)) z w (J n w)| ≤ ε⁻¹ * Ω c z w (J n w) := by
    by_cases hw : w = 0
    · simp [hw]
    have hu := ((hp'.1 c).2.2 z hz).2.2.1 w hw
    have hl := ((hm'.1 c).2.2 z hz).2.2.1 w hw
    rw [ricci_line_apply Ω ε c hz] at hu
    rw [ricci_line_apply Ω (-ε) c hz] at hl
    rw [J_apply,← div_eq_inv_mul,le_div_iff₀ hε,mul_comm,← abs_of_pos hε,← abs_mul,abs_le]
    constructor <;> linarith only [hu,hl]
  refine ⟨hline,fun {_} hA => abs_traceA_le hA hΩ c hz ?_ hline⟩
  intro v
  rw [curv_apply,sub_self,zero_div]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
