import ComplexFiberBundle.Geometry.Mabuchi.DeltaBochnerBound
import ComplexFiberBundle.Geometry.Mabuchi.DeltaEndpointBounds
import ComplexFiberBundle.Geometry.Mabuchi.DeltaSlope
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiSecondVariation

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

/-- Corrected slope, equal to the scalar-curvature pairing at both
ends of the segment. No limit of velocity fields is needed. -/
def pairedSlope (Ω : Forms n Y) (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ)
    (k C : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :=
  (∫ y, (k - globalScalar (ρ t) y) * timePotential U t y ∂volumeOf (ρ t)) +
  (∫ y, D ρ U (corrected Ω ρ U C ψ) t y ∂volumeOf (ρ t))

theorem slope_deriv (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (k C : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (t : ℝ) (G : RealGradient (ρ t) (timePotential U t)) :
    HasDerivAt (pairedSlope Ω ρ U k C ψ)
      ((∫ y, (k - globalScalar (ρ t) y) * acceleration ρ U t y ∂volumeOf (ρ t)) +
        (1/2:ℝ) * (∫ y, G.pairing G y ∂volumeOf (ρ t)) +
        ∫ y, D ρ U (D ρ U (corrected Ω ρ U C ψ)) t y ∂volumeOf (ρ t)) t := by
  have hf := smooth_corrected hΩ hU hρ hr C hψ
  exact (KEnergy.second_deriv hΩ hU hρ hr he (smooth_time hU) t k G G).add
    (integral_deriv hΩ hU hρ hr he (smooth_D hU hρ hr hf) t)

theorem integrated_bound (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {t δ C A M : ℝ} (hd : 0 < δ) (hC : 0 ≤ C) (hb : RicciBound Ω C)
    (hδ : ∀ y, acceleration ρ U t y * volumeRatio Ω (ρ t) y = δ)
    {ψ : ℝ → ℝ} (hψ : Correction A ψ) (hM : ∀ y, U t y ≤ M) (k : ℝ) :
    -((|k| + C * ((n:ℝ) + 1) + Real.exp (A+C*M+2) * C * (n:ℝ)) *
      (volumeOf Ω).real univ) * δ ≤ deriv (pairedSlope Ω ρ U k C ψ) t := by
  let f := corrected Ω ρ U C ψ
  let v := timePotential U t
  let a := acceleration ρ U t
  let g := ρ t
  let _ := Orbit.volume_finite (hρ t)
  have huv := smoothSlice hU (t:=t) univ_mem
  have hv := smoothTime hU (t:=t) univ_mem
  have ha := smooth_D hU hρ hr (smooth_time hU)
  have has := smoothSlice ha (t:=t) univ_mem
  have hf := smooth_corrected hΩ hU hρ hr C hψ.smooth
  have hfs := smoothSlice hf (t:=t) univ_mem
  obtain ⟨G⟩ := RealGradient.exists_grad (hρ t) hv
  rw [(slope_deriv hΩ hU hρ hr he k C hψ.smooth t G).deriv]
  have hH := smoothSlice (smooth_D hU hρ hr (smooth_D hU hρ hr hf)) (t:=t) univ_mem
  have hZ := Z_smooth (hρ t) hv (Z_smooth (hρ t) hv hfs)
  have hW := smoothSlice (smooth_gradient hρ hr ha hf) (t:=t) univ_mem
  have iW : (∫ y, (1/2:ℝ) * gradientAction g a (f t) y ∂volumeOf g) =
      -(∫ y, a y * lap g (f t) y ∂volumeOf g) := by
    rw [lap_green (hρ t) hfs has,integral_const_mul,integral_const_mul]
    ring
  have iT := trace_integral hΩ (hρ t) huv (he t)
  rw [Aubin.volume_eq hΩ huv (hρ t) (he t)] at iT
  exact integral_slope_lower (ν:=volumeOf (ρ t)) (S:=globalScalar g)
    (n:=(n:ℝ)) (k:=k) (C:=C) (δ:=δ) (E:=Real.exp (A+C*M+2))
    (V:=(volumeOf Ω).real univ) (c:=a) (T:=trace g Ω)
    (P:=G.pairing G) (X:=lap g a) (H:=D ρ U (D ρ U f) t)
    (Z:=Z g v (Z g v (f t))) (W:=fun y => (1/2:ℝ) * gradientAction g a (f t) y)
    (d:=lap g (f t))
    (comparison_at hΩ hU hρ hr he hd hC hb hδ hψ hM G k)
    (compactIntegral has.1) (compactIntegral (trace_continuous (hρ t) hΩ))
    (compactIntegral ((continuous_const.sub (globalScalar_continuous (hρ t))).mul has.1))
    (compactIntegral (G.pairing_continuous (hρ t) G))
    (compactIntegral (lap_continuous (hρ t) has))
    (compactIntegral hH.1) (compactIntegral hZ.1)
    (compactIntegral (continuous_const.mul hW.1))
    (compactIntegral (has.1.mul (lap_continuous (hρ t) hfs)))
    (acceleration_integral (U:=U) hΩ hρ hδ) iT
    (lap_integral (hρ t) has) (integral_ZZ_zero (hρ t) hv hfs) iW

theorem pairedSlope_endpoint (hΩ : Kahler Ω) (hU : SmoothAlong (n:=n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    {C A : ℝ} {ψ : ℝ → ℝ} (hψ : Correction A ψ)
    (t k : ℝ) (hh : ∀ y, 2 ≤ tilt Ω ρ U C t y + A) :
    pairedSlope Ω ρ U k C ψ t =
      ∫ y, (k - globalScalar (ρ t) y) * timePotential U t y ∂kahlerVolume (ρ t) := by
  have ht := smooth_tilt hΩ hU hρ hr C
  have hz : D ρ U (corrected Ω ρ U C ψ) t = fun _ => (0:ℝ) := by
    funext y
    exact (D_comp (ρ:=ρ) (U:=U) ht hψ.smooth t y).trans (by
      rw [hψ.endpoint _ (hh y),zero_mul])
  rw [pairedSlope,hz,integral_zero,add_zero,volumeOf_eq_dV (hρ t),dV_eq_kahlerVolume (hρ t)]

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

open EndpointComparison

private theorem speed_identity (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b) {δ : ℝ}
    (hδ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y,
      acceleration ρ U t y * volumeRatio Ω (ρ t) y = δ) :
    (∫ y, timePotential U 1 y ∂kahlerVolume (ρ 1)) =
      (∫ y, timePotential U 0 y ∂kahlerVolume (ρ 0)) + (volumeOf Ω).real univ * δ := by
  let f := fun t => ∫ y, timePotential U t y ∂volumeOf (ρ t)
  have hd := integral_deriv hΩ hU hρ hr he (smooth_time hU)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have ht : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (δ * (volumeOf Ω).real univ) t :=
    fun t h => (hd t).congr_deriv (acceleration_integral (U:=U) hΩ hρ (hδ t h))
  have h := velocity_endpoint_eq hc.continuousOn ht
  simpa only [f,volumeOf_eq_dV (hρ 0),volumeOf_eq_dV (hρ 1),dV_eq_kahlerVolume (hρ 0),
    dV_eq_kahlerVolume (hρ 1)] using h

private theorem slope_loss (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {δ C A M : ℝ} (hd : 0 < δ) (hC : 0 ≤ C) (hb : RicciBound Ω C)
    (hδ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, acceleration ρ U t y * volumeRatio Ω (ρ t) y = δ)
    {ψ : ℝ → ℝ} (hψ : Correction A ψ)
    (hM : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, U t y ≤ M) (k : ℝ)
    (h₀ : ∀ y, 2 ≤ tilt Ω ρ U C 0 y + A) (h₁ : ∀ y, 2 ≤ tilt Ω ρ U C 1 y + A) :
    (∫ y, (k - globalScalar (ρ 0) y) * timePotential U 0 y ∂kahlerVolume (ρ 0)) ≤
      (∫ y, (k - globalScalar (ρ 1) y) * timePotential U 1 y ∂kahlerVolume (ρ 1)) +
      ((|k| + C * ((n:ℝ) + 1) + Real.exp (A+C*M+2)*C*(n:ℝ)) *
      (volumeOf Ω).real univ) * δ := by
  have hf : Differentiable ℝ (pairedSlope Ω ρ U k C ψ) := by
    intro t
    obtain ⟨G⟩ := RealGradient.exists_grad (hρ t) (smoothTime hU (t:=t) univ_mem)
    exact (slope_deriv hΩ hU hρ hr he k C hψ.smooth t G).differentiableAt
  have hs := slope_endpoint hf.continuous.continuousOn (fun t _ => (hf t).hasDerivAt)
    (fun t ht => integrated_bound hΩ hU hρ hr he hd hC hb (hδ t ht) hψ (hM t ht) k)
  rw [pairedSlope_endpoint hΩ hU hρ hr hψ 0 k h₀,pairedSlope_endpoint hΩ hU hρ hr hψ 1 k h₁] at hs
  exact hs

/-- Uniform endpoint order for every positive perturbed geodesic.
The bound depends only on the reference form and endpoint data.
No regularity estimate uniform in the perturbation is assumed. -/
theorem integral_order (hΩ : Kahler Ω) (r : ℝ) : DeltaIntegralOrder Ω r := by
  intro P Q p q hp hq
  obtain ⟨C,hC,hb⟩ := uniform_ricci_bound hΩ
  obtain ⟨A,M,hA,hM⟩ := endpoint_bounds hΩ hp.2.1 hq.2.1 hp.1 hq.1 C
  obtain ⟨ψ,hψ⟩ := exists_correction A
  let V := (volumeOf Ω).real univ
  let L := (|r| + C * ((n:ℝ)+1) + Real.exp (A+C*M+2)*C*(n:ℝ)) * V
  let K := max 1 (max L V)
  have hLK : L ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hVK : V ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro δ U ρ hd h
  have h₀ : ∀ y, 2 ≤ tilt Ω ρ U C 0 y + A := by
    intro y
    rw [tilt,logRatio,h.hP,h.h0]
    exact (hA y).1
  have h₁ : ∀ y, 2 ≤ tilt Ω ρ U C 1 y + A := by
    intro y
    rw [tilt,logRatio,h.hQ,h.h1]
    exact (hA y).2
  have hs := slope_loss hΩ h.hU h.hρ h.hr h.he hd hC.le hb h.hδ hψ
    (hM δ U ρ hd h) r h₀ h₁
  have hv := speed_identity hΩ h.hU h.hρ h.hr h.he h.hδ
  rw [← h.hP,← h.hQ]
  exact ⟨hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLK hd.le)),
    hv.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hVK hd.le))⟩

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
