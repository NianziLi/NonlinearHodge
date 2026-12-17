import ComplexFiberBundle.Geometry.Mabuchi.BBVolumeWindow
import ComplexFiberBundle.Geometry.Mabuchi.BBFinitePartition
import ComplexFiberBundle.Geometry.Mabuchi.BBPartitionTest
import ComplexFiberBundle.Geometry.Mabuchi.BBStripUniform
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeRegularity
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeStripApproximation
import ComplexFiberBundle.Geometry.Mabuchi.EndpointSpeed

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
open Delta
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℕ → ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    {V : ℕ → ℝ → Y → ℝ} {η : Y → ℝ} {χ : ℝ → ℝ} {A C : ℝ}

open EndpointComparison Metric
variable {P Q : Forms n Y} {p q : Y → ℝ}

/-- Restrict the chartwise regularity theorem to a ball around each
point, using smoothness of the prescribed endpoints on the time faces. -/
theorem envelope_bounds (hp : Endpoint Ω p) (hq : Endpoint Ω q) :
    StripBounds n (envelope Ω p q) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [funext (envelope_start hp hq)]
    exact hp.smooth
  · rw [funext (envelope_finish hp hq)]
    exact hq.smooth
  · intro c w hw
    obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hw.2)
    have hx : w ∈ Ioo (0:ℝ) 1 ×ˢ ball w.2 r := ⟨hw.1,mem_ball_self hr⟩
    exact ((envelope_regular hp hq c w.2 hr hd).1.differentiableAt
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds hx)).differentiableWithinAt
  · intro c z hz
    obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hz)
    exact ⟨r,hr,(envelope_regular hp hq c z hr hd).2⟩

theorem weak_test (hK : LocalKernelLimit n)
    (hp : ∀ j, PotentialPath Ω (ρ j) (V j)) (hs : StripApproximation Ω U V)
    (hU : StripBounds n U)
    (hm : ∀ χ : ℝ → ℝ, TimeTest χ → Tendsto (fun j => ∫ t in (0:ℝ)..1,
      χ t * ∫ y, acceleration (ρ j) (V j) t y ∂volumeOf (ρ j t)) atTop (𝓝 0))
    (r : ℝ) : WeakTestBound Ω ρ V r := by
  classical
  let O := fun W : VolumeWindow Ω U => W.c.param '' interior W.K
  have ho (W : VolumeWindow Ω U) : IsOpen (O W) :=
    open_patch_image W.c isOpen_interior (interior_subset.trans W.dom)
  obtain ⟨s,a,η,hη,hη₀,hsub,hpart⟩ := finite_partition (n:=n) O ho (volume_window hK hp hs hU)
  obtain ⟨C,hC,hr⟩ := uniform_ricci_bound (hp 0).base
  have hsupp (i : s) : tsupport (η i) ⊆ (a i).c.param '' (a i).K :=
    (hsub i).trans (image_mono interior_subset)
  refine weakTest_of_flux (ℓ:=fun i => (a i).ℓ) hp hm hη hpart (fun i => (a i).offset) ?_ hC ?_ r
  · intro j i t y hy
    have hts : y ∈ tsupport (η i) := subset_tsupport _ hy
    obtain ⟨z,hz,rfl⟩ := hsupp i hts
    exact (a i).offset_eq (hp j) t hz
  · intro A _ χ hχ i ε hε
    exact (a i).cut_flux hp hs hU hχ (hη i) (hη₀ i) (hsupp i) hC hr (hm χ hχ) A ε hε

theorem endpoint_mean (hΩ : Kahler Ω)
    (hp : RepresentsForm Ω P p) (hq : RepresentsForm Ω Q q) :
    (∫ y, finishSpeed Ω p q y ∂kahlerVolume Q) ≤
      ∫ y, startSpeed Ω p q y ∂kahlerVolume P := by
  have hu : Endpoint Ω p := ⟨hΩ,hp.1,P,hp.2⟩
  have hv : Endpoint Ω q := ⟨hΩ,hq.1,Q,hq.2⟩
  rw [← dV_eq_kahlerVolume hq.2.1,← dV_eq_kahlerVolume hp.2.1,
    ← volumeOf_eq_dV hq.2.1,← volumeOf_eq_dV hp.2.1]
  exact endpoint_speed hu hv hp.2.1 hq.2.1 hp.2.2 hq.2.2

/-- K-energy endpoint inequality with the actual one-sided slopes of the
geodesic envelope. Only the local kernel limit remains as analytic input. -/
theorem envelope_order (hK : LocalKernelLimit n) (hΩ : Kahler Ω)
    (hp : RepresentsForm Ω P p) (hq : RepresentsForm Ω Q q) (r : ℝ) :
    (∫ y, (r - globalScalar P y) * startSpeed Ω p q y ∂kahlerVolume P) ≤
      ∫ y, (r - globalScalar Q y) * finishSpeed Ω p q y ∂kahlerVolume Q := by
  have hu : Endpoint Ω p := ⟨hΩ,hp.1,P,hp.2⟩
  have hv : Endpoint Ω q := ⟨hΩ,hq.1,Q,hq.2⟩
  have hmean := endpoint_mean hΩ hp hq
  obtain ⟨V,ρ,hpath,hs⟩ := envelope_potential_path hu hv
  obtain ⟨h₀,h₁,hd₀,hd₁,hm₀,hm₁⟩ := strip_uniform hp hq hpath hs
  obtain ⟨hv',hw,hu₀,hu₁,hv₀,hv₁⟩ := strip_fixed hp hq hpath hs
  have hc := strip_acceleration hpath hs
  have hm (χ : ℝ → ℝ) := weighted_acceleration_mass (χ := χ) hΩ hp hq hpath hc
    hu₀ hu₁ hv' hw hv₀ hv₁ hmean
  exact weak_order hp hq hpath h₀ h₁ hd₀ hd₁ hm₀ hm₁
    (weak_test hK hpath hs (envelope_bounds hu hv) hm r)

theorem segmentTest_of_local_kernel (hK : LocalKernelLimit n) (hΩ : Kahler Ω)
    (hp : RepresentsForm Ω P p) (hq : RepresentsForm Ω Q q) (r : ℝ) :
    SegmentTest Ω P Q p q r := by
  have hu : Endpoint Ω p := ⟨hΩ,hp.1,P,hp.2⟩
  have hv : Endpoint Ω q := ⟨hΩ,hq.1,Q,hq.2⟩
  exact test_of_envelope hu hv (envelope_order hK hΩ hp hq r)
    (endpoint_mean hΩ hp hq)

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
