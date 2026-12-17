import ComplexFiberBundle.Geometry.Mabuchi.MixedVolumeExpansion
import ComplexFiberBundle.Geometry.Mabuchi.RicciEnergy
import ComplexFiberBundle.Geometry.Mabuchi.AxisOrbitPotential

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection OrbitMinimum
open GeodesicTrace VolumeComparison MongeAmpere Aubin

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {A B : Forms n Y}


variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    {Ω P Q R : Forms n Y} {ι : Type*} {l : Filter ι} {g : ι → Forms n Y}
    {w : Y → ℝ} {v : ι → Y → ℝ}

/-- Taking finite differences of top-degree volumes suffices to pass to
the mixed measure. All shifts are by nonnegative multiples of B. -/
theorem trace_tendsto_of_shifts (hB : Kahler B)
    (hP : Kahler P) (hA : ∀ i, Kahler (g i)) (hw : Continuous w)
    (hv : ∀ i, Continuous (v i))
    (hs : ∀ m : ℕ, Tendsto
      (fun i => ∫ y, v i y ∂kahlerVolume (g i + (m : ℝ) • B)) l
      (𝓝 (∫ y, w y ∂kahlerVolume (P + (m : ℝ) • B))) ) :
    Tendsto (fun i => ∫ y, v i y * Delta.trace (g i) B y ∂kahlerVolume (g i)) l
      (𝓝 (∫ y, w y * Delta.trace P B y ∂kahlerVolume P)) := by
  obtain ⟨a,ha⟩ := mixed_volume_expansion n (Y := Y)
  have ht (i : ι) := ha (hA i) hB (hv i)
  simp_rw [ht,ha hP hB hw]
  exact tendsto_finsetSum _ fun j _ => (hs j.val).const_mul (a j)

/-- Resolving a possibly indefinite Ricci form as a rescaled difference
of positive forms, with the scalar curvature sign convention. -/
theorem ricci_integral_split (hA : Kahler A) (hQ : Kahler Q) (hR : Kahler R)
    {ε : ℝ} (hε : 0 < ε) (hr : KEnergy.RicciShift Q R ε)
    (hw : Continuous w) :
    (∫ y, w y * KEnergy.ricciTrace Q A y ∂kahlerVolume A) =
      ((∫ y, w y * Delta.trace A R y ∂kahlerVolume A) -
        (∫ y, w y * Delta.trace A Q y ∂kahlerVolume A)) / ε := by
  have he (y : Y) : w y * KEnergy.ricciTrace Q A y * ε =
      w y * Delta.trace A R y - w y * Delta.trace A Q y := by
    obtain ⟨c,x,hx,rfl⟩ := Orbit.covered (n := n) y
    let z := realAxes n x
    have hz : z ∈ c.dom := hx
    change w (c.param z) * KEnergy.ricciTrace Q A (c.param z) * ε =
      w (c.param z) * Delta.trace A R (c.param z) - w (c.param z) * Delta.trace A Q (c.param z)
    rw [KEnergy.ricci_in_chart hQ hA c hz,Delta.trace_chart hA hR c hz,
      Delta.trace_chart hA hQ c hz,← mul_sub,KEnergy.trace_shift hr _ c hz]
    ring
  have hint (B : Forms n Y) (hb : Kahler B) :
      Integrable (fun y => w y * Delta.trace A B y) (kahlerVolume A) := by
    rw [← dV_eq_kahlerVolume hA,← volumeOf_eq_dV hA]
    let _ := Orbit.volume_finite hA
    exact (hw.mul (Delta.trace_continuous hA hb)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [eq_div_iff hε.ne',← integral_mul_const,← integral_sub (hint R hR) (hint Q hQ)]
  exact integral_congr_ae (Eventually.of_forall he)

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem represents_add_nat {p : Y → ℝ} (hP : RepresentsForm Ω P p) (hB : Kahler B)
    (m : ℕ) : RepresentsForm (Ω + (m : ℝ) • B) (P + (m : ℝ) • B) p := by
  refine ⟨hP.1,kahler_add_nat hP.2.1 hB m,?_⟩
  intro c z hz a b
  change P c z a b + (m : ℝ) * B c z a b =
    Ω c z a b + (m : ℝ) * B c z a b + ddc p c z a b
  rw [hP.2.2 c z hz]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
