import ComplexFiberBundle.Geometry.Mabuchi.TwistedEnergy
import ComplexFiberBundle.Geometry.Mabuchi.GlobalScalarCurvature
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiLogRatio
import ComplexFiberBundle.Geometry.Mabuchi.VolumeCoefficientTrace

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin NonlinearHodge.PaperGeometry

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

def ricciTrace (Ω A : Forms n Y) (y : Y) : ℝ :=
  let c := selectedChart n y
  let z := reader c y
  Neg.neg (traceA (A c z) (curv (logDens (Ω c)) z))

def RicciShift (Ω R : Forms n Y) (ε : ℝ) : Prop :=
  ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
    R c z a b = Ω c z a b - ε * curv (logDens (Ω c)) z a b

variable {ε : ℝ}

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma trace_apply_sub (A B C : Bilinear n) :
    traceA A (B-C) = traceA A B - traceA A C := by
  simp only [traceA,sub_apply,mul_sub,Finset.sum_sub_distrib]

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma trace_shift (h : RicciShift Ω R ε) (B : Bilinear n) (c : Patch n Y) {z : Coord n}
    (hz : z ∈ c.dom) :
    traceA B (R c z) - traceA B (Ω c z) = ε * (-traceA B (curv (logDens (Ω c)) z)) := by
  rw [← trace_apply_sub]
  simp only [traceA,sub_apply,h c z hz,mul_neg,← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma affine_rate (A R : Forms n Y) (c : Patch n Y) (z : Coord n) :
    HasDerivAt (fun d => blend A R d c z) (R c z - A c z) 0 := by
  apply (affineLineD (A c z) (R c z - A c z) 0).congr_of_eventuallyEq
  filter_upwards with d
  ext a b
  rw [blend_apply]
  change _ = A c z a b + d * (R c z a b - A c z a b)
  ring

omit [CompactSpace Y] [T2Space Y] in
lemma volume_rate (hΩ : Kahler Ω) (hA : Kahler A) (hR : Kahler R)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    HasDerivAt (fun d : ℝ => volumeRatio Ω (blend A R d) (c.param z))
      ((traceA (A c z) (R c z) - traceA (A c z) (A c z)) * volumeRatio Ω A (c.param z)) 0 := by
  have hf : HasFDerivAt (volumeCoefficient (m := n)) (fderiv ℝ volumeCoefficient (A c z))
      (blend A R 0 c z) := by
    rw [blend_zero]
    exact ((coeffSmooth _).differentiableAt (by simp)).hasFDerivAt
  have h := compose_derivative (E := Bilinear n) (f := volumeCoefficient)
    (g := fun d => blend A R d c z) (v := R c z - A c z) hf (affine_rate A R c z)
  have halt (u) : (R c z - A c z) u u = 0 := by
    simp only [sub_apply,((hR.1 c).2.2 z hz).1,((hA.1 c).2.2 z hz).1,sub_zero]
  rw [volume_trace hA c hz _ halt,trace_apply_sub] at h
  apply HasDerivAt.congr_deriv ((h.div_const (volumeCoefficient (Ω c z))).congr_of_eventuallyEq
    (Eventually.of_forall (fun d => ratio_chart hΩ (compatible_blend hA.2 hR.2 d) c hz)))
  rw [OrbitMinimum.volumeRatio_chart hΩ hA c hz,mul_div_assoc]

def difference (Ω A R : Forms n Y) (d : ℝ) (y : Y) :=
  volumeRatio Ω (blend A R d) y - volumeRatio Ω (blend A Ω d) y

omit [CompactSpace Y] [T2Space Y] in
lemma difference_rate (hΩ : Kahler Ω) (hA : Kahler A) (hR : Kahler R)
    (hr : RicciShift Ω R ε) (y : Y) :
    HasDerivAt (fun d : ℝ => difference Ω A R d y)
      (ε * ricciTrace Ω A y * volumeRatio Ω A y) 0 := by
  let c := selectedChart n y
  obtain ⟨hz,he,_⟩ := readSpec c (show y ∈ chartSet c from selected_mem _)
  have h := (volume_rate hΩ hA hR c hz).sub (volume_rate hΩ hA hΩ c hz)
  rw [he,← sub_mul,sub_sub_sub_cancel_right,trace_shift hr _ c hz] at h
  exact h

omit [CompactSpace Y] [T2Space Y] in
lemma density_smooth (hΩ : Kahler Ω) (hA : Kahler A) (hR : Kahler R) :
    SmoothAlong (n := n) univ (fun d => volumeRatio Ω (blend A R d)) :=
  smooth_ratio hΩ (smooth_blend (forms_const ℝ hA) (forms_const ℝ hR) contDiff_id)
    (fun d => compatible_blend hA.2 hR.2 d)

omit [CompactSpace Y] [T2Space Y] in
lemma difference_smooth (hΩ : Kahler Ω) (hA : Kahler A) (hR : Kahler R) :
    SmoothAlong (n := n) univ (difference Ω A R) :=
  fun c => (density_smooth hΩ hA hR c).sub (density_smooth hΩ hA hΩ c)

theorem ricci_cont (hΩ : Kahler Ω) (hA : Kahler A) (hR : Kahler R)
    (hp : 0 < ε) (hr : RicciShift Ω R ε) :
    Continuous (ricciTrace Ω A) := by
  have hs := (smoothTime (difference_smooth hΩ hA hR) (t := 0) univ_mem).1
  obtain ⟨hRat,hpos,_⟩ := volumeRatio_volumeOf hΩ hA
  have h := (hs.div hRat.1 (fun y => (hpos y).ne')).div_const ε
  apply h.congr
  intro y
  change deriv (fun d => difference Ω A R d y) 0 / volumeRatio Ω A y / ε = _
  rw [(difference_rate hΩ hA hR hr y).deriv,mul_div_cancel_right₀ _ (hpos y).ne',
    mul_div_cancel_left₀ _ hp.ne']

end ComplexFiberBundle.Geometry.Mabuchi.KEnergy
end
