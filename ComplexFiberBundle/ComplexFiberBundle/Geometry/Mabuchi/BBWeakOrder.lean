import ComplexFiberBundle.Geometry.Mabuchi.BBWeakTesting
import ComplexFiberBundle.Geometry.Mabuchi.WeakRicciTrace

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open OrbitMinimum Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω P Q : Forms n Y} {p q v w : Y → ℝ}

variable {ρ : ℕ → ℝ → Forms n Y} {U : ℕ → ℝ → Y → ℝ} {r : ℝ}

/-- Against smoothly represented forms, the two terms of the Ricci pairing
converge by weak convergence of the ordinary and Ricci weighted measures. -/
theorem trace_slope_tendsto {ι : Type*} {l : Filter ι} {g : ι → Forms n Y}
    {u V : ι → Y → ℝ} (hΩ : Kahler Ω) (hp : RepresentsForm Ω P p)
    (hA : ∀ i, RepresentsForm Ω (g i) (u i)) (hu : TendstoUniformly u p l)
    (hv : Continuous v) (hV : ∀ i, Continuous (V i)) (hc : TendstoUniformly V v l)
    (r : ℝ) :
    Tendsto (fun i => ∫ y, (r - KEnergy.ricciTrace P (g i) y) * V i y ∂volumeOf (g i)) l
      (𝓝 (∫ y, (r - globalScalar P y) * v y ∂kahlerVolume P)) := by
  have hP := hp.2.1
  have hvol := WeakGeodesic.volume_tendsto hΩ hp hA hu hv hV hc
  have htr := WeakGeodesic.ricci_trace_tendsto hΩ hP hp hA hu hv hV hc
  rw [← self_ricci hP,split_ricci_pairing hP hP hv]
  refine ((hvol.const_mul r).sub htr).congr' (Eventually.of_forall ?_)
  intro i
  have hi := (hA i).2.1
  have he := (volumeOf_eq_dV hi).trans (dV_eq_kahlerVolume hi)
  exact (split_ricci_pairing hP hi (hV i) r).symm.trans
    (congrArg (fun μ : Measure Y => ∫ y, (r - KEnergy.ricciTrace P (g i) y) * V i y ∂μ) he.symm)

/-- A joint uniform limit of potentials and velocities gives the limiting
Mabuchi slope of the entropy support based at the endpoint metric. -/
theorem supported_slope_tendsto {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hp : RepresentsForm Ω P p) (hU : ∀ j, PotentialPath Ω (ρ j) (U j))
    (hu : TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) p
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s))
    (hv : TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2) v
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s)) (r : ℝ) :
    Tendsto (fun z : ℕ × ℝ =>
        deriv (entropySupport Ω P (ρ z.1)) z.2 + b Ω (ρ z.1) (U z.1) r z.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s)
      (𝓝 (∫ y, (r - globalScalar P y) * v y ∂kahlerVolume P)) := by
  have hΩ := (hU 0).base
  have ha (z : ℕ × ℝ) : RepresentsForm Ω (ρ z.1 z.2) (U z.1 z.2) :=
    ⟨smoothSlice (hU z.1).smooth univ_mem,(hU z.1).positive z.2,(hU z.1).equation z.2⟩
  have hc (z : ℕ × ℝ) : Continuous (timePotential (U z.1) z.2) :=
    (smoothTime (hU z.1).smooth (t := z.2) univ_mem).1
  have hv' := restrict_to_endpoint (U := fun j => timePotential (U j)) hs hv
  have hw : Continuous v := hv'.continuous (Eventually.of_forall fun j => hc (j,s)).frequently
  have ht := trace_slope_tendsto (g := fun z : ℕ × ℝ => ρ z.1 z.2)
    (u := fun z => U z.1 z.2) (V := fun z => timePotential (U z.1) z.2)
    hΩ hp ha hu hw hc hv r
  refine ht.congr' (Eventually.of_forall ?_)
  intro z
  exact (b_add_support_deriv hΩ hp.2.1 (hU z.1).smooth (hU z.1).positive
    (hU z.1).regular (hU z.1).equation r z.2).symm

/-- From the weak variation inequality to the comparison of endpoint K-energy
slopes. Only the endpoint density ratios need converge uniformly. -/
theorem weak_order
    (hp : RepresentsForm Ω P p) (hq : RepresentsForm Ω Q q)
    (hU : ∀ j, PotentialPath Ω (ρ j) (U j))
    (hu₀ : TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) p (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0))
    (hu₁ : TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) q (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1))
    (hv₀ : TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2) v
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0))
    (hv₁ : TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2) w
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1))
    (hd₀ : TendstoUniformly (fun j => volumeRatio Ω (ρ j 0)) (volumeRatio Ω P) atTop)
    (hd₁ : TendstoUniformly (fun j => volumeRatio Ω (ρ j 1)) (volumeRatio Ω Q) atTop)
    (ht : WeakTestBound Ω ρ U r) :
    (∫ y, (r - globalScalar P y) * v y ∂kahlerVolume P) ≤
      (∫ y, (r - globalScalar Q y) * w y ∂kahlerVolume Q) :=
  weak_order_of_limits hp hq hU hu₀ hu₁ hd₀ hd₁
    (supported_slope_tendsto (s := 0) ⟨le_rfl,zero_le_one⟩ hp hU hu₀ hv₀ r)
    (supported_slope_tendsto (s := 1) ⟨zero_le_one,le_rfl⟩ hq hU hu₁ hv₁ r) ht


end ComplexFiberBundle.Geometry.Mabuchi.BB
end
