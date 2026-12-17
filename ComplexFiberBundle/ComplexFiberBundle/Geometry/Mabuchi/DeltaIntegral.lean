import ComplexFiberBundle.Geometry.Mabuchi.DeltaMaterial
import Batteries.Tactic.OpenPrivate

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

open private timeDirection spaceDirection from
  ComplexFiberBundle.Geometry.Mabuchi.PotentialTimeCalculus
open private variation rate rate_cont from
  ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem smooth_time (hf : SmoothAlong (n := n) univ f) :
    SmoothAlong (n := n) univ (timePotential f) := by
  intro c p hp
  have h : IsOpen ((univ : Set ℝ) ×ˢ c.dom) := isOpen_univ.prod c.openDom
  apply ContDiffAt.contDiffWithinAt
  have hd := dSmooth ((hf c).contDiffAt (h.mem_nhds hp))
  apply (hd.clm_apply (contDiffAt_const (c := ((1:ℝ), (0 : Coord n))))).congr_of_eventuallyEq
  filter_upwards [h.mem_nhds hp] with q hq
  exact (timeDirection ((hf c).contDiffAt (h.mem_nhds hq))).deriv

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem spatial_smooth (hf : SmoothAlong (n := n) univ f)
    (c : Patch n Y) {q : ℝ × Coord n} (hq : q.2 ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => fderiv ℝ (f p.1 ∘ c.param) p.2) q := by
  let ι : Coord n →L[ℝ] ℝ × Coord n := ContinuousLinearMap.inr ℝ ℝ (Coord n)
  have h : univ ×ˢ c.dom ∈ 𝓝 q :=
    (isOpen_univ.prod c.openDom).mem_nhds ⟨trivial,hq⟩
  have hd := dSmooth ((hf c).contDiffAt h)
  apply (hd.clm_comp (contDiffAt_const (c := ι))).congr_of_eventuallyEq
  filter_upwards [h] with p hp
  exact ContinuousLinearMap.ext fun a =>
    spaceDirection ((hf c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hp)) a

theorem gradient_chart {u v : Y → ℝ} (hA : Kahler A)
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    gradientAction A u v (c.param z) = fderiv ℝ (v ∘ c.param) z (field A u c z) := by
  have h := action_in_chart (variation hA hu).1 (patchDiff hv) c hz
  rwa [perturb_zero] at h

theorem field_smooth (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (hf : SmoothAlong (n := n) univ f)
    (c : Patch n Y) {q : ℝ × Coord n} (hq : q.2 ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => field (ρ p.1) (f p.1) c p.2) q := by
  have h : univ ×ˢ c.dom ∈ 𝓝 q :=
    (isOpen_univ.prod c.openDom).mem_nhds ⟨trivial,hq⟩
  have ha := (hr c).contDiffAt h
  have hp : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => dcOne (f p.1 ∘ c.param) p.2) q :=
    ((clmAt (rotateCovector n) _).comp q (spatial_smooth hf c hq)).neg
  refine smoothSolution ha hp ?_ ?_
  · filter_upwards [h] with p hq'
    exact (good_in_chart (hρ p.1) c hq'.2).2
  · filter_upwards [h] with p hq'
    have h₁ := (variation (hρ p.1) (smoothSlice hf (t := p.1) univ_mem)).1.contraction c _ hq'.2
    rwa [perturb_zero] at h₁

theorem smooth_gradient (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (hU : SmoothAlong (n := n) univ U) (hf : SmoothAlong (n := n) univ f) :
    SmoothAlong (n := n) univ (fun t => gradientAction (ρ t) (U t) (f t)) := by
  intro c
  apply ContDiffOn.congr (f := fun p : ℝ × Coord n =>
    fderiv ℝ (f p.1 ∘ c.param) p.2 (field (ρ p.1) (U p.1) c p.2))
  · intro q hq
    exact ((spatial_smooth hf c hq.2).clm_apply
      (field_smooth hρ hr hU c hq.2)).contDiffWithinAt
  · intro p hp
    exact gradient_chart (hρ p.1) (smoothSlice hU univ_mem)
      (smoothSlice hf univ_mem) c hp.2

theorem smooth_D (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (hf : SmoothAlong (n := n) univ f) :
    SmoothAlong (n := n) univ (D ρ U f) := by
  intro c
  exact (smooth_time hf c).sub (contDiffOn_const.mul
    (smooth_gradient hρ hr (smooth_time hU) hf c))

/-- Transport of a test function against the volume of Ω + ddᶜU. -/
theorem integral_deriv (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (hf : SmoothAlong (n := n) univ f) (t : ℝ) :
    HasDerivAt (fun s => ∫ y, f s y ∂volumeOf (ρ s))
      (∫ y, D ρ U f t y ∂volumeOf (ρ t)) t := by
  let v := timePotential U t
  let w := timePotential f t
  let L := linearize Ω (ρ t) v
  let a := fun s y => weight Ω (ρ s) 1 y * f s y
  let g := fun y => weight Ω (ρ t) 1 y * w y
  have hv : SmoothPotential (n := n) v := smoothTime hU univ_mem
  have hw : SmoothPotential (n := n) w := smoothTime hf univ_mem
  have ht := smoothSlice hf (t := t) univ_mem
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have ha : SmoothFamily n a :=
    smooth_line (family_smooth hΩ hρ hr hf) (l := fun r => (r,1))
      (contDiff_id.prodMk contDiff_const)
  have hd (y : Y) : HasDerivAt (fun r => a r y) (g y + 1/2 * (f t y * L y)) t := by
    have hp := point_weight hΩ hρ (b := fun _ => (1:ℝ)) (t := t) h₁ hv
      (blend_deriv_t hr hU he 1 t) y
    rw [blend_one] at hp
    apply (hp.mul (timeAt hf univ_mem y)).congr_deriv
    unfold g w L
    ring
  have hL : Continuous L := rate_cont hΩ (variation (hρ t) hv).1 (rate hΩ (hρ t) hv)
  have hg : Continuous g := (weight_cont hΩ (hρ t) 1).mul hw.1
  have hI := deriv_integral hΩ ha hd
  have hi : Integrable (fun y => 1/2 * (f t y * L y)) (dV Ω) :=
    continuous_integrable hΩ (continuous_const.mul (ht.1.mul hL))
  rw [integral_add (continuous_integrable hΩ hg) hi,integral_const_mul] at hI
  have hG := (smoothSlice (smooth_gradient hρ hr (smooth_time hU) hf) (t := t) univ_mem).1
  have heq {u : Y → ℝ} (hu : SmoothPotential (n := n) u) (r : ℝ) :
      Pairing Ω (ρ r) u 1 = ∫ y, u y ∂volumeOf (ρ r) := by
    rw [pairing_eq hΩ (hρ r) hu h₁,blend_one]
  change HasDerivAt (fun r => Pairing Ω (ρ r) (f r) 1)
    (Pairing Ω (ρ t) w 1 + 1/2 * (∫ y, f t y * linearize Ω (ρ t) v y ∂dV Ω)) t at hI
  rw [heq hw,green hΩ (hρ t) hv ht,integral_neg,← volumeOf_eq_dV (hρ t)] at hI
  apply (hI.congr_of_eventuallyEq (Eventually.of_forall fun r =>
    (heq (smoothSlice hf (t:=r) univ_mem) r).symm)).congr_deriv
  let _ := Orbit.volume_finite (hρ t)
  have h1 : Integrable (timePotential f t) (volumeOf (ρ t)) :=
    hw.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun y => 1/2 * gradientAction (ρ t) (timePotential U t) (f t) y)
      (volumeOf (ρ t)) :=
    (show Continuous (fun y => 1/2 * gradientAction (ρ t) (timePotential U t) (f t) y) from continuous_const.mul hG).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold D w v
  rw [integral_sub h1 h2,integral_const_mul,mul_neg,sub_eq_add_neg]

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
