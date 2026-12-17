import ComplexFiberBundle.Geometry.Mabuchi.MixedTraceLimit
import ComplexFiberBundle.Geometry.Mabuchi.WeakMass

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

variable {p : Y → ℝ} {u : ι → Y → ℝ}

/-- The mixed measure associated with a fixed positive form converges
against uniformly convergent continuous test functions. -/
theorem mixed_trace_tendsto (hΩ : Kahler Ω) (hB : Kahler B)
    (hP : RepresentsForm Ω P p) (hA : ∀ i, RepresentsForm Ω (g i) (u i))
    (hu : TendstoUniformly u p l) (hw : Continuous w)
    (hv : ∀ i, Continuous (v i)) (hc : TendstoUniformly v w l) :
    Tendsto (fun i => ∫ y, v i y * Delta.trace (g i) B y ∂kahlerVolume (g i)) l
      (𝓝 (∫ y, w y * Delta.trace P B y ∂kahlerVolume P)) := by
  refine trace_tendsto_of_shifts hB hP.2.1 (fun i => (hA i).2.1) hw hv fun m => ?_
  exact volume_tendsto (kahler_add_nat hΩ hB m) (represents_add_nat hP hB m)
    (fun i => represents_add_nat (hA i) hB m) hu hw hv hc

/-- No sign assumption on the Ricci form of the fixed metric Q is needed.
The contraction is taken with respect to the varying metrics. -/
theorem ricci_trace_tendsto (hΩ : Kahler Ω) (hQ : Kahler Q)
    (hP : RepresentsForm Ω P p) (hA : ∀ i, RepresentsForm Ω (g i) (u i))
    (hu : TendstoUniformly u p l) (hw : Continuous w)
    (hv : ∀ i, Continuous (v i)) (hc : TendstoUniformly v w l) :
    Tendsto (fun i => ∫ y, v i y * KEnergy.ricciTrace Q (g i) y ∂kahlerVolume (g i)) l
      (𝓝 (∫ y, w y * KEnergy.ricciTrace Q P y ∂kahlerVolume P)) := by
  obtain ⟨ε,R,hε,hR,hr⟩ := positiveRicciPerturbation hQ
  have h1 := mixed_trace_tendsto hΩ hR hP hA hu hw hv hc
  have h2 := mixed_trace_tendsto hΩ hQ hP hA hu hw hv hc
  have ht (i : ι) := ricci_integral_split (hA i).2.1 hQ hR hε hr (hv i)
  simp_rw [ht,ricci_integral_split hP.2.1 hQ hR hε hr hw]
  exact (h1.sub h2).div_const ε

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
