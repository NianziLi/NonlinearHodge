import ComplexFiberBundle.Geometry.Mabuchi.RicciEnergy

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Equivariant Aubin NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.Mabuchi.KEnergy

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A R : Forms n Y} {u v : Y → ℝ}

variable {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

open private family_coeff_pos family_ratio family_ratio_chart family_volume_transport
  family_fixed_smooth from ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration

open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open private compose_derivative from ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi


/-- Relative entropy with respect to the reference volume, unnormalized. -/
def entropy (Ω A : Forms n Y) := ∫ y, Real.log (volumeRatio Ω A y) ∂volumeOf A

def entropySlope (Ω A : Forms n Y) (y : Y) := Real.log (volumeRatio Ω A y) + 1

theorem entropySlope_smooth (hΩ : Kahler Ω) (hA : Kahler A) :
    SmoothPotential (n := n) (entropySlope Ω A) := by
  obtain ⟨hf,hp,_⟩ := volumeRatio_volumeOf hΩ hA
  exact ⟨(hf.1.log (fun y => (hp y).ne')).add continuous_const,
    fun c => ((hf.2 c).log (fun x _ => (hp (c.param x)).ne')).add contDiffOn_const⟩

lemma linearized_trace (hΩ : Kahler Ω) (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    (c : Patch n Y) (hc : SmoothPatch c) {z : Coord n} (hz : z ∈ c.dom) :
    linearize Ω A u (c.param z) =
      traceA (A c z) (MongeAmpere.delta (u ∘ c.param) z) * volumeRatio Ω A (c.param z) := by
  let D := MongeAmpere.delta (u ∘ c.param) z
  have hf : HasFDerivAt (volumeCoefficient (m := n)) (fderiv ℝ volumeCoefficient (A c z))
      (A c z + (0 : ℝ) • D) := by
    have hh : A c z + (0:ℝ) • D = A c z := by
      ext a b
      change A c z a b + 0 * D a b = A c z a b
      ring
    rw [hh]
    exact ((coeffSmooth _).differentiableAt (by simp)).hasFDerivAt
  have h := compose_derivative (E := Bilinear n) (f := volumeCoefficient)
    (g := fun d : ℝ => A c z + d • D) (v := D) hf (affineLineD (A c z) D 0)
  have halt (a) : D a a = 0 := by simp only [D,MongeAmpere.delta_apply,sub_self]
  rw [volume_trace hA c hz _ halt] at h
  refine (ratio_deriv hΩ hA hu (c.param z)).unique ?_
  apply HasDerivAt.congr_deriv ((h.div_const (volumeCoefficient (Ω c z))).congr_of_eventuallyEq
    (Eventually.of_forall (fun d => ratio_in_chart hΩ hA hu c hc hz d)))
  rw [volumeRatio_chart hΩ hA c hz,mul_div_assoc]

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma delta_trace (A : Bilinear n) (u : Y → ℝ) (c : Patch n Y) (z : Coord n) :
    traceA A (MongeAmpere.delta ((fun y => u y + 1) ∘ c.param) z) =
      2 * traceA A (curv (u ∘ c.param) z) := by
  have he (a b : Coord n) : MongeAmpere.delta ((fun y => u y + 1) ∘ c.param) z a b =
      2 * curv (u ∘ c.param) z a b := by
    have hd : ddc (fun y => u y + 1) c z a b = ddc u c z a b := by rw [ddc_plus]
    rw [MongeAmpere.delta_apply,curv_apply]
    unfold ddc at hd
    linarith
  simp only [traceA,he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem entropySlope_trace (hΩ : Kahler Ω) (hA : Kahler A) (y : Y) :
    (1/2:ℝ) * linearize Ω A (entropySlope Ω A) y =
      volumeRatio Ω A y * (ricciTrace Ω A y - globalScalar A y) := by
  obtain ⟨c,hc,hy⟩ := smoothPatchCover (n := n) y
  obtain ⟨hz,he,_⟩ := readSpec c hy
  suffices h : (1/2:ℝ) * linearize Ω A (entropySlope Ω A) (c.param (reader c y)) =
      volumeRatio Ω A (c.param (reader c y)) *
      (ricciTrace Ω A (c.param (reader c y)) - globalScalar A (c.param (reader c y))) by
    rwa [he] at h
  rw [linearized_trace hΩ hA (entropySlope_smooth hΩ hA) c hc hz,
    ricci_in_chart hΩ hA c hz,globalScalar_in_chart hA c hz,scalar]
  unfold entropySlope
  rw [delta_trace _ (fun y => Real.log (volumeRatio Ω A y)),curv_logRatio hΩ hA c hz,trace_apply_sub]
  ring

lemma ratio_rate (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) (y : Y) :
    HasDerivAt (fun r => volumeRatio Ω (ρ r) y)
      ((1/2:ℝ) * linearize Ω (ρ t) (timePotential U t) y) t := by
  have h := point_weight hΩ hρ (b := fun _ => 1) (t := t) (k := 1/2)
    ⟨zero_le_one,le_rfl⟩ (smoothTime hU univ_mem) (blend_deriv_t hr hU he 1 t) y
  simp only [weight,blend_one] at h
  exact h

theorem entropy_deriv (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) :
    HasDerivAt (fun r => entropy Ω (ρ r))
      (∫ y, (ricciTrace Ω (ρ t) y - globalScalar (ρ t) y) * timePotential U t y
        ∂volumeOf (ρ t)) t := by
  let A := ρ t
  let v := timePotential U t
  let w := fun r => volumeRatio Ω (ρ r)
  let f := fun r y => w r y * Real.log (w r y)
  let g := fun y => (1/2:ℝ) * (entropySlope Ω A y * linearize Ω A v y)
  have hw : SmoothFamily n w := smooth_ratio hΩ (F := ρ) hr (fun r => (hρ r).2)
  have hp (r : ℝ) (y : Y) : w r y ≠ 0 := ((volumeRatio_volumeOf hΩ (hρ r)).2.1 y).ne'
  have hf : SmoothFamily n f :=
    fun c => (hw c).mul ((hw c).log (fun p _ => hp _ _))
  have hg (y : Y) : HasDerivAt (fun r => f r y) (g y) t := by
    have h := ratio_rate hΩ hU hρ hr he t y
    apply (h.mul (h.log (hp t y))).congr_deriv
    change _ + w t y * (_ / w t y) = _
    rw [mul_div_cancel₀ _ (hp t y)]
    unfold g entropySlope A v
    ring
  have hh : HasDerivAt (fun r => entropy Ω (ρ r)) (∫ y, g y ∂dV Ω) t := by
    apply (deriv_integral hΩ hf hg).congr_of_eventuallyEq
    filter_upwards with r
    exact (test_eq (u := fun y => Real.log (w r y)) hΩ (hρ r)
      ((volumeRatio_volumeOf hΩ (hρ r)).1.1.log (hp r))).symm
  have hv : SmoothPotential (n := n) v := smoothTime hU univ_mem
  have hA : Kahler A := hρ t
  have hc : Continuous (fun y => (ricciTrace Ω A y - globalScalar A y) * v y) :=
    ((ricci_continuous hΩ hA).sub (globalScalar_continuous hA)).mul hv.1
  apply hh.congr_deriv
  unfold g
  rw [integral_const_mul,green_symmetry hΩ hA hv (entropySlope_smooth hΩ hA),
    ← integral_const_mul,← test_eq hΩ hA hc,test]
  apply integral_congr_ae
  filter_upwards with y
  change (1/2:ℝ) * (v y * linearize Ω A (entropySlope Ω A) y) =
    volumeRatio Ω A y * ((ricciTrace Ω A y - globalScalar A y) * v y)
  rw [mul_left_comm,entropySlope_trace hΩ hA]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.KEnergy
end
