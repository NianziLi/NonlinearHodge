import ComplexFiberBundle.Geometry.Mabuchi.BBPartition
import ComplexFiberBundle.Geometry.Mabuchi.BBAccelerationMass
import ComplexFiberBundle.Geometry.Mabuchi.BBWeakOrder
import ComplexFiberBundle.Geometry.Mabuchi.SegmentTest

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
open Equivariant HolomorphicVariation Orbit Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω P Q : Forms n Y} {p q : Y → ℝ}
    {ρ : ℕ → ℝ → Forms n Y} {U : ℕ → ℝ → Y → ℝ}

open WeakGeodesic EndpointComparison

private lemma finite_lower {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ) (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ i (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, -δ ≤ f i j)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, -ε ≤ (∑ i, f i j) + u j := by
  let N := (Fintype.card ι : ℝ)
  have hn : 0 < N + 1 := by unfold N; positivity
  let d := ε / (N + 1)
  have hd : 0 < d := div_pos he hn
  have hh : ∀ᶠ j in atTop, ∀ i, -d ≤ f i j :=
    eventually_all.mpr fun i => h i d hd
  filter_upwards [hh,hu.eventually (eventually_gt_nhds (neg_neg_of_pos hd))] with j hj hu'
  have H : ∑ _i : ι, -d ≤ ∑ i, f i j := Finset.sum_le_sum fun i _ => hj i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have heq : -ε = N * (-d) + (-d) := by
    have h₁ := mul_div_cancel₀ ε hn.ne'
    change (N+1)*d = ε at h₁
    linarith only [h₁]
  rw [heq]
  exact add_le_add H hu'.le

variable {ι : Type} [Fintype ι] {η ℓ : ι → Y → ℝ} {C : ℝ}

/-- Finitely many lower bounds with arbitrary error suffice. The term
containing the scalar parameter tends to zero with the acceleration. -/
theorem weakTest_of_flux (hU : ∀ j, PotentialPath Ω (ρ j) (U j))
    (hm : ∀ χ : ℝ → ℝ, TimeTest χ → Tendsto (fun j => ∫ t in (0:ℝ)..1,
      χ t * ∫ y, acceleration (ρ j) (U j) t y ∂volumeOf (ρ j t)) atTop (𝓝 0))
    (hη : ∀ i, SmoothPotential (n := n) (η i))
    (hs : ∀ y, ∑ i, η i y = 1)
    (hℓ : ∀ i, SmoothPotential (n := n) (ℓ i))
    (hlocal : ∀ j i (t : ℝ), ∀ y, η i y ≠ 0 →
      L (ρ j) (U j) (fun _ => ℓ i) t y = reference Ω (ρ j) (U j) 0 t y)
    (hC : 0 < C)
    (hflux : ∀ A : ℝ, 0 ≤ A → ∀ χ, TimeTest χ → ∀ i (ε : ℝ),
      0 < ε → ∀ᶠ j in atTop, -ε ≤ flux (ρ j) (U j) χ (η i)
        (fun t y => max (logRatio Ω (ρ j) t y) (-A - C * U j t y) + ℓ i y)) (r : ℝ) :
    WeakTestBound Ω ρ U r := by
  refine ⟨C,hC,?_⟩
  intro A hA χ hχ ε he
  let f := fun i j => flux (ρ j) (U j) χ (η i)
    (fun t y => max (logRatio Ω (ρ j) t y) (-A - C * U j t y) + ℓ i y)
  let u := fun j => r * (∫ t in (0:ℝ)..1,
    χ t * ∫ y, acceleration (ρ j) (U j) t y ∂volumeOf (ρ j t))
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [mul_zero] using (hm χ hχ).const_mul r
  filter_upwards [finite_lower f u hu (hflux A hA χ hχ) ε he] with j hj
  unfold f u at hj
  rw [cut_assembly (hU j) hχ hη hs hℓ (hlocal j) A C r,sub_add_cancel] at hj
  exact hj

/-- The local logarithmic-density flux estimates give the endpoint
comparison test for the genuine envelope, using only the limiting
inequality between its mean velocities. -/
theorem segmentTest_of_flux
    (hp : RepresentsForm Ω P p) (hq : RepresentsForm Ω Q q)
    (hU : ∀ j, PotentialPath Ω (ρ j) (U j))
    (ha : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, 0 ≤ acceleration (ρ j) (U j) t y)
    (hlim :
      TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) p (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0) ∧
      TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) q (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1) ∧
      TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2)
        (startSpeed Ω p q) (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0) ∧
      TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2)
        (finishSpeed Ω p q) (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1) ∧
      TendstoUniformly (fun j => volumeRatio Ω (ρ j 0)) (volumeRatio Ω P) atTop ∧
      TendstoUniformly (fun j => volumeRatio Ω (ρ j 1)) (volumeRatio Ω Q) atTop)
    (hmean : (∫ y, finishSpeed Ω p q y ∂kahlerVolume Q) ≤
      ∫ y, startSpeed Ω p q y ∂kahlerVolume P)
    (hη : ∀ i, SmoothPotential (n := n) (η i))
    (hs : ∀ y, ∑ i, η i y = 1)
    (hℓ : ∀ i, SmoothPotential (n := n) (ℓ i))
    (hlocal : ∀ j i (t : ℝ), ∀ y, η i y ≠ 0 →
      L (ρ j) (U j) (fun _ => ℓ i) t y = reference Ω (ρ j) (U j) 0 t y)
    (hC : 0 < C)
    (hflux : ∀ A : ℝ, 0 ≤ A → ∀ χ, TimeTest χ → ∀ i (ε : ℝ),
      0 < ε → ∀ᶠ j in atTop, -ε ≤ flux (ρ j) (U j) χ (η i)
        (fun t y => max (logRatio Ω (ρ j) t y) (-A - C * U j t y) + ℓ i y)) (r : ℝ) :
    SegmentTest Ω P Q p q r := by
  obtain ⟨hu₀,hu₁,hv₀,hv₁,hd₀,hd₁⟩ := hlim
  have hΩ := (hU 0).base
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hv₀' := restrict_to_endpoint (U := fun j => timePotential (U j)) h₀ hv₀
  have hv₁' := restrict_to_endpoint (U := fun j => timePotential (U j)) h₁ hv₁
  have hc (t : ℝ) (j : ℕ) : Continuous (timePotential (U j) t) :=
    (smoothTime (hU j).smooth (t := t) univ_mem).1
  have hv := hv₀'.continuous (Eventually.of_forall (hc 0)).frequently
  have hw := hv₁'.continuous (Eventually.of_forall (hc 1)).frequently
  have hm (χ : ℝ → ℝ) := weighted_acceleration_mass (χ := χ) hΩ hp hq hU ha
    (restrict_to_endpoint h₀ hu₀) (restrict_to_endpoint h₁ hu₁) hv hw hv₀' hv₁' hmean
  have ht := weakTest_of_flux hU hm hη hs hℓ hlocal hC hflux r
  exact test_of_envelope ⟨hΩ,hp.1,P,hp.2⟩ ⟨hΩ,hq.1,Q,hq.2⟩
    (weak_order hp hq hU hu₀ hu₁ hv₀ hv₁ hd₀ hd₁ ht) hmean

end ComplexFiberBundle.Geometry.Mabuchi.BB
end