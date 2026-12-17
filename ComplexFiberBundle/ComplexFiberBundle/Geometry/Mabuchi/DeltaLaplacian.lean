import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi
import ComplexFiberBundle.Geometry.Mabuchi.VolumeCoefficientTrace
import ComplexFiberBundle.Geometry.Mabuchi.UniformRicciBound
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin

namespace ComplexFiberBundle.Geometry.Mabuchi.Delta
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A : Forms n Y} {ρ : ℝ → Forms n Y} {U f : ℝ → Y → ℝ}

open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open Equivariant
open private family_coeff_pos from ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration
open private deltaComposition patchAt variation rate rate_cont from
  ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

variable {u v : Y → ℝ}

/-- The complex Laplacian, with the factor corresponding to ddᶜ
rather than the full real exterior derivative of −df ∘ J. -/
def lap (A : Forms n Y) (u : Y → ℝ) (y : Y) := (1/2:ℝ) * linearize A A u y

omit [CompactSpace Y] [T2Space Y] in
private theorem ratio_overlap (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) (s : ℝ) :
    ratio A A u s (c.param z) =
      volumeCoefficient (perturb A u s c z) / volumeCoefficient (A c z) := by
  let d := patchAt (n := n) (c.param z)
  have hd : c.param z ∈ chartSet d :=
    (Classical.choose_spec (smoothPatchCover (n := n) (c.param z))).2
  let g := changeParam c d
  let P := fderiv ℝ g z
  obtain ⟨hg,hg',he⟩ := transition_data c d hz hd
  have hh : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w := by
    filter_upwards [c.openDom.mem_nhds hz,
      (c.hol z hz).continuousAt.tendsto (d.openImage.mem_nhds hd)] with w hw hw'
    exact (transition_data c d hw hw').2.1
  have hs : ContDiffAt ℝ ∞ g z := contDiffAt_of_eventually_differentiableAt hh
  have hu' : u ∘ c.param =ᶠ[𝓝 z] (u ∘ d.param) ∘ g :=
    he.mono fun _ h => congrArg u h
  have hδ : MongeAmpere.delta (u ∘ c.param) z = MongeAmpere.delta ((u ∘ d.param) ∘ g) z := by
    unfold MongeAmpere.delta
    rw [hu'.fderiv.fderiv_eq]
  have ha : A c z = frameForm (A d (g z)) P := by
    ext a b
    exact hA.2 c d z g hz hg hg' he a b
  have hb : perturb A u s c z = frameForm (perturb A u s d (g z)) P := by
    ext a b
    change A c z a b + s * MongeAmpere.delta (u ∘ c.param) z a b =
      A d (g z) (P a) (P b) + s * MongeAmpere.delta (u ∘ d.param) (g z) (P a) (P b)
    rw [hA.2 c d z g hz hg hg' he a b,hδ]
    exact congrArg (fun x : ℝ => A d (g z) (P a) (P b) + s * x)
      (deltaComposition hs hh ((hu.2 d).contDiffAt (d.openDom.mem_nhds hg)) a b)
  change volumeCoefficient (perturb A u s d (g z)) / volumeCoefficient (A d (g z)) = _
  apply (div_eq_div_iff (family_coeff_pos hA d hg).ne' (family_coeff_pos hA c hz).ne').mpr
  rw [ha,hb,volumeInFrame,volumeInFrame]
  ring

omit [CompactSpace Y] [T2Space Y] in
private theorem normalized_rate (hA : Kahler A)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    (B : Bilinear n) (hb : ∀ a, B a a = 0) :
    HasDerivAt (fun s : ℝ => volumeCoefficient (A c z + s • B) / volumeCoefficient (A c z))
      (traceA (A c z) B) 0 := by
  have hh : A c z + (0:ℝ) • B = A c z := by
    ext a b
    change A c z a b + 0 * B a b = _
    ring
  have hc : HasFDerivAt (volumeCoefficient (m := n)) (fderiv ℝ volumeCoefficient (A c z))
      (A c z + (0:ℝ) • B) := by
    rw [hh]
    exact ((coeffSmooth _).differentiableAt (by simp)).hasFDerivAt
  have hd := hc.comp_hasDerivAt 0 (affineLineD (A c z) B 0)
  rw [volume_trace hA c hz B hb] at hd
  have he := hd.div_const (volumeCoefficient (A c z))
  rw [mul_div_cancel_right₀ _ (family_coeff_pos hA c hz).ne'] at he
  exact he

omit [CompactSpace Y] [T2Space Y] in
theorem lap_chart (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    lap A u (c.param z) = traceA (A c z) (curv (u ∘ c.param) z) := by
  have h := normalized_rate hA c hz (MongeAmpere.delta (u ∘ c.param) z)
    (fun a => by rw [MongeAmpere.delta_apply,sub_self])
  have he : HasDerivAt (fun s => ratio A A u s (c.param z))
      (traceA (A c z) (MongeAmpere.delta (u ∘ c.param) z)) 0 :=
    h.congr_of_eventuallyEq (Eventually.of_forall (ratio_overlap hA hu c hz))
  unfold lap linearize
  rw [he.deriv,traceA,traceA,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [curv_apply,MongeAmpere.delta_apply]
  ring

theorem lap_continuous (hA : Kahler A) (hu : SmoothPotential (n := n) u) :
    Continuous (lap A u) :=
  continuous_const.mul (rate_cont hA (variation hA hu).1 (rate hA hA hu))

theorem lap_green (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    (hv : SmoothPotential (n := n) v) :
    (∫ y, v y * lap A u y ∂volumeOf A) =
      ∫ y, -(1/2:ℝ) * gradientAction A v u y ∂volumeOf A := by
  have he (y : Y) : v y * lap A u y = 1/2 * (v y * linearize A A u y) := by
    unfold lap
    ring
  rw [volumeOf_eq_dV hA]
  simp_rw [he]
  rw [integral_const_mul,integral_const_mul,green_symmetry hA hA hu hv,
    green hA hA hv hu,integral_neg,mul_neg,neg_mul]

theorem lap_integral (hA : Kahler A) (hu : SmoothPotential (n := n) u) :
    (∫ y, lap A u y ∂volumeOf A) = 0 := by
  have hv : SmoothPotential (n := n) (fun _ : Y => (1:ℝ)) :=
    ⟨continuous_const,fun _ => contDiffOn_const⟩
  have he (y : Y) : lap A u y = 1/2 * (1 * linearize A A u y) := by
    rw [one_mul];rfl
  rw [volumeOf_eq_dV hA]
  simp_rw [he]
  rw [integral_const_mul,green hA hA hu hv]
  have hz (y : Y) : gradientAction A u (fun _ => 1) y = 0 := by
    unfold gradientAction
    simp [Function.comp_def]
  simp [hz]

/-- Complex trace of Ω with respect to A, written intrinsically via
the initial logarithmic volume variation along the segment to Ω. -/
def trace (A Ω : Forms n Y) (y : Y) : ℝ :=
  (n:ℝ) + deriv (fun s => weight A Ω s y) 0

omit [CompactSpace Y] [T2Space Y] in
theorem trace_chart (hA : Kahler A) (hΩ : Kahler Ω)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    trace A Ω (c.param z) = traceA (A c z) (Ω c z) := by
  have halt (b : Coord n) : (Ω c z - A c z) b b = 0 := by
    change Ω c z b b - A c z b b = 0
    rw [((hΩ.1 c).2.2 z hz).1,((hA.1 c).2.2 z hz).1,sub_zero]
  have hs : HasDerivAt (fun s => weight A Ω s (c.param z))
      (traceA (A c z) (Ω c z - A c z)) 0 := by
    apply (normalized_rate hA c hz _ halt).congr_of_eventuallyEq
    filter_upwards with s
    have he : blend A Ω s c z = A c z + s • (Ω c z - A c z) := by
      ext a b
      rw [blend_apply]
      change _ = A c z a b + s * (Ω c z a b - A c z a b)
      ring
    rw [weight_chart hA hΩ c hz,he]
  have ht : traceA (A c z) (Ω c z - A c z) =
      traceA (A c z) (Ω c z) - traceA (A c z) (A c z) := by
    simp only [traceA,sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [trace,hs.deriv,ht,traceA_self hA c hz]
  ring

theorem trace_smooth (hA : Kahler A) (hΩ : Kahler Ω) :
    SmoothPotential (n := n) (trace A Ω) := by
  apply smoothFromPatches
  intro c z hz
  have ha := (hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
  have hb := (hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
  have hs := ((dSmooth (coeffSmooth (A c z))).comp z ha).clm_apply hb
  apply (hs.div ((coeffSmooth _).comp z ha) (family_coeff_pos hA c hz).ne').congr_of_eventuallyEq
  filter_upwards [c.openDom.mem_nhds hz] with x hx
  change trace A Ω (c.param x) =
    fderiv ℝ volumeCoefficient (A c x) (Ω c x) / volumeCoefficient (A c x)
  rw [trace_chart hA hΩ c hx,volume_trace hA c hx _ ((hΩ.1 c).2.2 x hx).1,
    mul_div_cancel_right₀ _ (family_coeff_pos hA c hx).ne']

theorem trace_continuous (hA : Kahler A) (hΩ : Kahler Ω) :
    Continuous (trace A Ω) := (trace_smooth hA hΩ).1

theorem trace_eq (hΩ : Kahler Ω) (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b) (y : Y) :
    trace A Ω y = (n:ℝ) - lap A u y := by
  obtain ⟨c,x,hx,rfl⟩ := Orbit.covered (n:=n) y
  let z := realAxes n x
  have hz : z ∈ c.dom := hx
  change trace A Ω (c.param z) = (n:ℝ) - lap A u (c.param z)
  have heq : Ω c z = A c z - curv (u ∘ c.param) z := by
    ext a b
    change Ω c z a b = A c z a b - curv (u ∘ c.param) z a b
    rw [he c z hz,curv_apply]
    unfold ddc
    ring
  have ht : traceA (A c z) (Ω c z) =
      traceA (A c z) (A c z) - traceA (A c z) (curv (u ∘ c.param) z) := by
    rw [heq]
    simp only [traceA,sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [trace_chart hA hΩ c hz,lap_chart hA hu c hz,ht,traceA_self hA c hz]

theorem trace_integral (hΩ : Kahler Ω) (hA : Kahler A)
    (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b) :
    (∫ y, trace A Ω y ∂volumeOf A) = (n:ℝ) * (volumeOf A).real univ := by
  let _ := Orbit.volume_finite hA
  have hL : Integrable (lap A u) (volumeOf A) :=
    (lap_continuous hA hu).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [trace_eq hΩ hA hu he]
  rw [integral_sub (integrable_const _) hL,lap_integral hA hu,sub_zero,integral_const,
    smul_eq_mul,mul_comm]

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
