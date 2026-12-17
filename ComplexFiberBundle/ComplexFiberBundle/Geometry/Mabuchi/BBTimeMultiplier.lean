import ComplexFiberBundle.Geometry.Mabuchi.BBGreenData
import ComplexFiberBundle.Geometry.Mabuchi.TraceComposition

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection Orbit Delta

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A : Forms n Y} {ρ : ℝ → Forms n Y} {U f h b : ℝ → Y → ℝ}

variable {w : Y → ℝ} {χ : ℝ → ℝ}

theorem lap_const_mul (hA : Kahler A) (hw : SmoothPotential (n := n) w)
    (a : ℝ) (y : Y) :
    lap A (fun z => a * w z) y = a * lap A w y := by
  have ha : SmoothPotential (n := n) (fun z => a * w z) :=
    ⟨continuous_const.mul hw.1,fun p => contDiffOn_const.mul (hw.2 p)⟩
  let p := selectedChart n y
  let x := reader p y
  have hx : x ∈ p.dom := (readSpec p (selected_mem _)).1
  have he : p.param x = y := (readSpec p (selected_mem _)).2.1
  have h := curv_const_mul ((hw.2 p).contDiffAt (p.openDom.mem_nhds hx)) a
  rw [← he,lap_chart hA ha p hx,lap_chart hA hw p hx,← traceA_smul]
  exact congrArg (traceA (A p x)) h

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem time_smooth (hχ : ContDiff ℝ ∞ χ) :
    SmoothAlong (n := n) univ (fun t (_ : Y) => χ t) :=
  fun _ => (hχ.comp contDiff_fst).contDiffOn

variable [CompactSpace Y] [T2Space Y]

private theorem gradient_const_mul (A : Forms n Y) (u : Y → ℝ)
    (hw : SmoothPotential (n := n) w) (a : ℝ) (y : Y) :
    gradientAction A u (fun z => a * w z) y = a * gradientAction A u w y := by
  have he := Spatial.read_comp (field A u) hw
    (χ := fun s => a * s) (contDiff_const.mul contDiff_id) y
  rw [((hasDerivAt_id' (w y)).const_mul a).deriv,mul_one] at he
  exact he

omit [CompactSpace Y] [T2Space Y] in
theorem D_time (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ) (χ : ℝ → ℝ) (t : ℝ) (y : Y) :
    D ρ U (fun s _ => χ s) t y = deriv χ t := by
  simp [D,timePotential,gradientAction,Function.comp_def]

theorem D_time_mul (hf : SmoothAlong (n := n) univ f) (hχ : ContDiff ℝ ∞ χ)
    (t : ℝ) (y : Y) :
    D ρ U (fun s z => χ s * f s z) t y =
      χ t * D ρ U f t y + deriv χ t * f t y := by
  rw [D_mul (time_smooth hχ) hf,D_time]

theorem DD_time_mul (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ) (hf : SmoothAlong (n := n) univ f) (hχ : ContDiff ℝ ∞ χ)
    (t : ℝ) (y : Y) :
    D ρ U (D ρ U (fun s z => χ s * f s z)) t y =
      deriv (deriv χ) t * f t y + 2 * deriv χ t * D ρ U f t y +
        χ t * D ρ U (D ρ U f) t y := by
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hd := smooth_D hU hρ hr hf
  have ha : SmoothAlong (n := n) univ (fun s z => χ s * D ρ U f s z) :=
    fun p => (time_smooth hχ p).mul (hd p)
  have hb : SmoothAlong (n := n) univ (fun s z => deriv χ s * f s z) :=
    fun p => (time_smooth hχ' p).mul (hf p)
  have he : D ρ U (fun s z => χ s * f s z) =
      fun s z => χ s * D ρ U f s z + deriv χ s * f s z :=
    funext fun s => funext (D_time_mul hf hχ s)
  rw [he,D_add ha hb,D_time_mul hd hχ,D_time_mul hf hχ']
  ring

/-- Leibniz rule for multiplication by a smooth function of time. -/
theorem L_time_mul (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ) (hf : SmoothAlong (n := n) univ f) (hχ : ContDiff ℝ ∞ χ)
    (t : ℝ) (y : Y) :
    L ρ U (fun s z => χ s * f s z) t y =
      deriv (deriv χ) t * f t y + 2 * deriv χ t * D ρ U f t y +
        χ t * L ρ U f t y := by
  have hv := smoothTime hU (t := t) univ_mem
  have hw := smoothSlice hf (t := t) univ_mem
  unfold L
  rw [DD_time_mul hU hρ hr hf hχ,ZZ_const_mul (hρ t) hv hw,
    gradient_const_mul _ _ hw,lap_const_mul (hρ t) hw]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
