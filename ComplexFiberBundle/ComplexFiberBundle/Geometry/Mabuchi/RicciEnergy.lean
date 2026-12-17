import ComplexFiberBundle.Geometry.Mabuchi.RicciTrace
import ComplexFiberBundle.Geometry.Mabuchi.PositiveRicciPerturbation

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


variable {ε : ℝ}

theorem test_ricci (hΩ : Kahler Ω) (hA : Kahler A) (hR : Kahler R)
    (hp : 0 < ε) (hr : RicciShift Ω R ε) (hu : SmoothPotential (n := n) u) :
    deriv (fun d => test Ω (blend A R d) u) 0 - deriv (fun d => test Ω (blend A Ω d) u) 0 =
    ε * ∫ y, ricciTrace Ω A y * u y ∂volumeOf A := by
  let f := fun d y => difference Ω A R d y * u y
  have hf : SmoothFamily n f := fun c =>
    (difference_smooth hΩ hA hR c).mul (along_const hu c)
  let g := fun y => ε * (family_ratio Ω A y * (ricciTrace Ω A y * u y))
  have hg (y : Y) : HasDerivAt (fun d => f d y) (g y) 0 := by
    apply ((difference_rate hΩ hA hR hr y).mul_const (u y)).congr_deriv
    unfold g volumeRatio
    ring
  have he (d : ℝ) : test Ω (blend A R d) u - test Ω (blend A Ω d) u =
      ∫ y, f d y ∂dV Ω := by
    have hint (B : Forms n Y) (hB : Kahler B) :
        Integrable (fun y => family_ratio Ω (blend A B d) y * u y) (dV Ω) :=
      continuous_integrable hΩ
        ((smoothSlice (density_smooth hΩ hA hB) (t := d) univ_mem).1.mul hu.1)
    rw [test,test,← integral_sub (hint _ hR) (hint _ hΩ)]
    apply integral_congr_ae
    filter_upwards with y
    exact (sub_mul _ _ _).symm
  have h := (deriv_integral hΩ hf hg).congr_of_eventuallyEq (Eventually.of_forall he)
  unfold g at h
  rw [integral_const_mul] at h
  rw [← test_eq (u := fun y => ricciTrace Ω A y * u y) hΩ hA ((ricci_cont hΩ hA hR hp hr).mul hu.1)]
  exact ((test_deriv hΩ hA hR hu).hasDerivAt.sub
    (test_deriv hΩ hA hΩ hu).hasDerivAt).unique h

/-- Integral of the trace of the reference Ricci form along the straight segment. -/
def ricciTerm (Ω A : Forms n Y) (u : Y → ℝ) :=
  ∫ s in (0:ℝ)..1, ∫ y, ricciTrace Ω (blend Ω A s) y * u y ∂volumeOf (blend Ω A s)

private theorem interval_rate (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..1, f (r,s))
      (∫ s in (0:ℝ)..1, deriv (fun r => f (r,s)) 0) 0 := by
  let D (s : ℝ) := (fderiv ℝ f (0,s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hd := hasFDerivAt_parameterIntervalIntegral f (hf.of_le (by simp)) 0 1 0
  have h : HasDerivAt (fun r => ∫ s in (0:ℝ)..1, f (r,s))
      ((∫ s in (0:ℝ)..1, D s) 1) 0 := hd.hasDerivAt
  have hc : Continuous D := ((hf.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  apply h.congr_deriv
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable (μ := volume) 0 1) 1]
  apply intervalIntegral.integral_congr
  intro s _
  have hp : HasFDerivAt (fun r : ℝ => (r,s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_id 0).prodMk (hasFDerivAt_const s 0)
  have dq : HasDerivAt (fun r => f (r,s)) (D s 1) 0 :=
    ((hf.differentiable (by simp) (0,s)).hasFDerivAt.comp 0 hp).hasDerivAt
  exact dq.deriv.symm

theorem variation_eq (hΩ : Kahler Ω) (hA : Kahler A) (hR : Kahler R)
    (hp : 0 < ε) (hr : RicciShift Ω R ε) (hu : SmoothPotential (n := n) u) :
    variation Ω A R u - variation Ω A Ω u = ε * ricciTerm Ω A u := by
  let F := fun (B : Forms n Y) (p : ℝ × ℝ) => test Ω (blend (blend Ω A p.2) B p.1) u
  have hs (B : Forms n Y) (hB : Kahler B) : ContDiff ℝ ∞ (F B) := by
    have hf : SmoothFamily n (fun _ : ℝ × ℝ => u) :=
      fun c => (hu.2 c).comp contDiffOn_snd (fun _ h => h.2)
    exact test_smooth hΩ (smooth_blend (smooth_blend (forms_const (ℝ × ℝ) hΩ)
      (forms_const (ℝ × ℝ) hA) contDiff_snd) (forms_const (ℝ × ℝ) hB) contDiff_fst)
      (fun p => compatible_blend (compatible_blend hΩ.2 hA.2 p.2) hB.2 p.1) hf
  have D (B : Forms n Y) (hB : Kahler B) :
      HasDerivAt (deformation Ω A B u) (variation Ω A B u) 0 :=
    (interval_rate _ (hs B hB)).differentiableAt.hasDerivAt
  have h := interval_rate (fun p => F R p - F Ω p) ((hs R hR).sub (hs Ω hΩ))
  have he (d : ℝ) : deformation Ω A R u d - deformation Ω A Ω u d =
      ∫ s in (0:ℝ)..1, F R (d,s) - F Ω (d,s) := by
    have hi (B : Forms n Y) (hB : Kahler B) :
        IntervalIntegrable (fun s => F B (d,s)) volume 0 1 :=
      ((hs B hB).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    exact (intervalIntegral.integral_sub (hi _ hR) (hi _ hΩ)).symm
  refine ((D R hR).sub (D Ω hΩ)).unique
    ((h.congr_of_eventuallyEq (Eventually.of_forall he)).congr_deriv ?_)
  rw [ricciTerm,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs'
  rw [uIcc_of_le zero_le_one] at hs'
  have hB := blend_kahler hΩ hA hs'
  exact ((test_deriv hΩ hB hR hu).hasDerivAt.sub
    (test_deriv hΩ hB hΩ hu).hasDerivAt).deriv.trans (test_ricci hΩ hB hR hp hr hu)

theorem ricci_in_chart (hΩ : Kahler Ω) (hA : Kahler A) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) :
    ricciTrace Ω A (c.param z) = -traceA (A c z) (curv (logDens (Ω c)) z) := by
  obtain ⟨ε,R,hp,hR,hr⟩ := positiveRicciPerturbation hΩ
  have h := (volume_rate hΩ hA hR c hz).sub (volume_rate hΩ hA hΩ c hz)
  rw [← sub_mul,sub_sub_sub_cancel_right,trace_shift hr _ c hz] at h
  exact mul_left_cancel₀ hp.ne' (mul_right_cancel₀ ((volumeRatio_volumeOf hΩ hA).2.1 _).ne'
    ((difference_rate hΩ hA hR hr _).unique h))

theorem ricci_continuous (hΩ : Kahler Ω) (hA : Kahler A) :
    Continuous (ricciTrace Ω A) := by
  obtain ⟨_,_,hp,hR,hr⟩ := positiveRicciPerturbation hΩ
  exact ricci_cont hΩ hA hR hp hr

theorem ricci_deriv (hΩ : Kahler Ω)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) :
    HasDerivAt (fun r => ricciTerm Ω (ρ r) (U r))
      (∫ y, ricciTrace Ω (ρ t) y * timePotential U t y ∂volumeOf (ρ t)) t := by
  obtain ⟨ε,R,hp,hR,hshift⟩ := positiveRicciPerturbation hΩ
  have h := ((variation_deriv hΩ hR hU hρ hr he t).sub
    (variation_deriv hΩ hΩ hU hρ hr he t)).div_const ε
  rw [test_ricci hΩ (hρ t) hR hp hshift (smoothTime hU univ_mem),
    mul_div_cancel_left₀ _ hp.ne'] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with r
  exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans
    (variation_eq hΩ (hρ r) hR hp hshift (smoothSlice hU univ_mem)).symm)

end ComplexFiberBundle.Geometry.Mabuchi.KEnergy
end
