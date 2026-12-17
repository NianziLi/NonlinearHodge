import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Filter Set Topology MeasureTheory
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Aubin MongeAmpere

variable {Ω A B : Forms n Y} {u v : Y → ℝ}

omit [BorelSpace Y] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem ddc_combination (hu : SmoothPotential (n := n) u)
    (hv : SmoothPotential (n := n) v) (r s : ℝ)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    ddc (fun x => r * u x + s * v x) c z a b =
      r * ddc u c z a b + s * ddc v c z a b := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ (u ∘ c.param)) z :=
    ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)).fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (v ∘ c.param)) z :=
    ((hv.2 c).contDiffAt (c.openDom.mem_nhds hz)).fderiv_right (by simp)
  have he : fderiv ℝ (fderiv ℝ ((fun x => r * u x + s * v x) ∘ c.param)) z =
      r • fderiv ℝ (fderiv ℝ (u ∘ c.param)) z + s • fderiv ℝ (fderiv ℝ (v ∘ c.param)) z := by
    apply HasFDerivAt.fderiv
    refine (((h₁.differentiableAt (by simp)).hasFDerivAt.const_smul r).add
      ((h₂.differentiableAt (by simp)).hasFDerivAt.const_smul s)).congr_of_eventuallyEq ?_
    filter_upwards [c.openDom.mem_nhds hz] with y hy
    have h := ((hu.2 c).contDiffAt (c.openDom.mem_nhds hy)).differentiableAt (by simp)
    have h' := ((hv.2 c).contDiffAt (c.openDom.mem_nhds hy)).differentiableAt (by simp)
    exact ((h.hasFDerivAt.const_smul r).add (h'.hasFDerivAt.const_smul s)).fderiv
  simp only [ddc,he,add_apply,smul_apply,smul_eq_mul]
  ring

private theorem transition_integral {p g f : ℝ → ℝ} (hs : ContDiff ℝ ∞ p)
    (h₀ : p 0 = 0) (h₁ : p 1 = 1) (hf : Continuous f)
    (hder : ∀ t, HasDerivAt g (f (p t) * deriv p t) t) :
    g 1 - g 0 = ∫ t in (0:ℝ)..1, f t := by
  have hD : Continuous (deriv p) := hs.continuous_deriv (by simp)
  have hd (t) : HasDerivAt p (deriv p t) t := (hs.differentiable (by simp) t).hasDerivAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g) (a := 0) (b := 1) (f' := fun t => f (p t) * deriv p t)
      (fun t _ => hder t) (((hf.comp hs.continuous).mul hD).intervalIntegrable _ _)
  have hj := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (f := p) (f' := deriv p) (g := f) (fun t _ => hd t) hD.continuousOn hf
  rw [h₀,h₁] at hj
  exact hi.symm.trans hj

private theorem AM_affine_deriv (hΩ : Kahler Ω)
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (hb : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, B c z a b = Ω c z a b + ddc v c z a b)
    {p : ℝ → ℝ} (hs : ContDiff ℝ ∞ p) (hp : ∀ t, p t ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun s => AM Ω (fun y => (1 - p s) * u y + p s * v y))
      (Pairing A B (fun y => v y - u y) (p t) * deriv p t) t := by
  have hd (t) : HasDerivAt p (deriv p t) t := (hs.differentiable (by simp) t).hasDerivAt
  let U := fun t y => (1 - p t) * u y + p t * v y
  let ρ := fun t => blend A B (p t)
  have hw : SmoothPotential (n := n) (fun y => v y - u y) :=
    ⟨hv.1.sub hu.1,fun c => (hv.2 c).sub (hu.2 c)⟩
  have hU : SmoothAlong (n := n) univ U := by
    intro c
    have ht : ContDiffOn ℝ ∞ (fun x : ℝ × Coord n => p x.1) (univ ×ˢ c.dom) :=
      (hs.comp contDiff_fst).contDiffOn
    exact (((contDiffOn_const (c := (1:ℝ))).sub ht).mul ((along_const hu) c)).add (ht.mul ((along_const hv) c))
  have hr : Regular ρ := by
    intro c
    have ht : ContDiffOn ℝ ∞ (fun x : ℝ × Coord n => p x.1) (univ ×ˢ c.dom) :=
      (hs.comp contDiff_fst).contDiffOn
    exact (smooth_mul ((contDiffOn_const (c := (1:ℝ))).sub ht) ((regular_const hA) c)).add
      (smooth_mul ht ((regular_const hB) c))
  have he (t) (c : Patch n Y) z (hz : z ∈ c.dom) a b :
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b := by
    unfold ρ U
    rw [blend_apply,ha c z hz,hb c z hz,ddc_combination hu hv _ _ c z hz]
    ring
  have htime (t : ℝ) : timePotential U t = fun y => deriv p t * (v y - u y) := by
    funext y
    have h := (((hd t).const_sub 1).mul_const (u y)).add ((hd t).mul_const (v y))
    exact h.deriv.trans (by ring)
  have h := AM_deriv (ρ := ρ) (U := U) hΩ hU (fun t => blend_kahler hA hB (hp t)) hr he t
  rw [htime,integral_const_mul] at h
  rw [pairing_eq hA hB hw (hp t),mul_comm]
  exact h

private theorem continuous_snd (f : ℝ → ℝ)
    (h : Continuous (fun p : ℝ × ℝ => f p.2)) : Continuous f := by
  have h₀ : Continuous (fun t : ℝ => ((0:ℝ),t)) := continuous_const.prodMk continuous_id
  exact h.comp h₀

private theorem continuous_pair (hA : Kahler A) (hB : Kahler B)
    (hu : SmoothPotential (n := n) u) : Continuous (Pairing A B u) := by
  have h := pairing_smooth (ρ := fun _ => B) (U := fun _ => u) hA (fun _ => hB)
    (regular_const hB) (along_const hu)
  exact continuous_snd (Pairing A B u) h.continuous

private theorem AM_segment_of_path (hΩ : Kahler Ω)
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (hb : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, B c z a b = Ω c z a b + ddc v c z a b)
    {p : ℝ → ℝ} (hs : ContDiff ℝ ∞ p) (hp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (h₀ : p 0 = 0) (h₁ : p 1 = 1) :
    AM Ω v - AM Ω u = ∫ t in (0:ℝ)..1, ∫ y, (v y - u y) ∂volumeOf (blend A B t) := by
  let U := fun t y => (1 - p t) * u y + p t * v y
  have hw : SmoothPotential (n := n) (fun y => v y - u y) :=
    ⟨hv.1.sub hu.1,fun c => (hv.2 c).sub (hu.2 c)⟩
  have hi := transition_integral (g := fun t => AM Ω (U t))
    (f := Pairing A B (fun y => v y - u y)) hs h₀ h₁ (continuous_pair hA hB hw)
    (AM_affine_deriv hΩ hu hv hA hB ha hb hs hp)
  have hv' : U 1 = v := by funext y; simp [U,h₁]
  have hu' : U 0 = u := by funext y; simp [U,h₀]
  rw [hv',hu'] at hi
  refine hi.trans (intervalIntegral.integral_congr ?_)
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact pairing_eq hA hB hw ht

/-- Evaluate the energy difference along the affine segment by first
parametrizing it with a smooth map of the entire real line into [0,1]. -/
theorem AM_segment (hΩ : Kahler Ω)
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (hb : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, B c z a b = Ω c z a b + ddc v c z a b) :
    AM Ω v - AM Ω u = ∫ t in (0:ℝ)..1, ∫ y, (v y - u y) ∂volumeOf (blend A B t) := by
  apply AM_segment_of_path hΩ hu hv hA hB ha hb (p := Real.smoothTransition)
  · exact Real.smoothTransition.contDiff
  · exact fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  · exact Real.smoothTransition.zero_of_nonpos le_rfl
  · exact Real.smoothTransition.one_of_one_le le_rfl

theorem AM_mono (hΩ : Kahler Ω)
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (hb : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, B c z a b = Ω c z a b + ddc v c z a b)
    (h : ∀ y, u y ≤ v y) : AM Ω u ≤ AM Ω v := by
  rw [← sub_nonneg,AM_segment hΩ hu hv hA hB ha hb]
  exact intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => integral_nonneg fun y => sub_nonneg.mpr (h y))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
