import ComplexFiberBundle.Geometry.Mabuchi.MabuchiSecondVariation
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiFirstVariation
import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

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

open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

/-- Total scalar curvature is constant along every smooth path in
the fixed potential class. -/
theorem total_deriv (hΩ : Kahler Ω)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) :
    HasDerivAt (fun r => ∫ y, globalScalar (ρ r) y ∂volumeOf (ρ r)) 0 t := by
  let g := fun s => globalScalar (ρ s)
  have hg : SmoothAlong (n := n) univ g := scalar_smooth hρ hr
  obtain ⟨G⟩ := RealGradient.exists_grad (hρ t) (smoothTime hU (t := t) univ_mem)
  have hd (y : Y) : Delta.D ρ U g t y = -(1/2:ℝ) * G.op y := by
    change deriv (fun s => globalScalar (ρ s) y) t -
      (1/2:ℝ) * gradientAction (ρ t) (timePotential U t) (globalScalar (ρ t)) y = _
    rw [(global_scalar_variation hΩ hU hρ hr he t G y).deriv]
    ring
  apply (Delta.integral_deriv hΩ hU hρ hr he hg t).congr_deriv
  simp_rw [hd]
  rw [integral_const_mul,volumeOf_eq_dV (hρ t),dV_eq_kahlerVolume (hρ t),
    G.op_mean_zero (hρ t),mul_zero]

/-- The straight segment can be parametrized smoothly on the entire
real line while keeping both endpoints in the positive range. -/
theorem total_eq (hΩ : Kahler Ω) (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b) :
    (∫ y, globalScalar A y ∂volumeOf A) = ∫ y, globalScalar Ω y ∂volumeOf Ω := by
  let p := Real.smoothTransition
  have hs : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff
  have hp (t : ℝ) : p t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  have h₀ : p 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have h₁ : p 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  let U := fun t y => p t * u y
  let ρ := fun t => blend Ω A (p t)
  have hU : SmoothAlong (n := n) univ U :=
    fun c => (hs.comp contDiff_fst).contDiffOn.mul (along_const hu c)
  have hρ (t : ℝ) : Kahler (ρ t) := blend_kahler hΩ hA (hp t)
  have hr : Regular ρ := smooth_blend (forms_const ℝ hΩ) (forms_const ℝ hA) hs
  have he' (t : ℝ) (c : Patch n Y) z (hz : z ∈ c.dom) (a b : Coord n) :
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b := by
    unfold ρ U
    rw [blend_apply,he c z hz,scale_ddc hu _ c z hz]
    ring
  have hd := total_deriv hΩ hU hρ hr he'
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simpa only [ρ,h₀,h₁,blend_one,blend_zero] using h

theorem total_at_cscK (hΩ : Kahler Ω) (hA : Kahler A)
    (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    {k : ℝ} (ha : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (A c) x = k) :
    (∫ y, globalScalar Ω y ∂volumeOf Ω) = (volumeOf Ω).real univ * k := by
  have hc (y : Y) : globalScalar A y = k :=
    ha (selectedChart n y) _ (readSpec _ (selected_mem y)).1
  rw [← total_eq hΩ hA hu he]
  simp_rw [hc]
  rw [integral_const,smul_eq_mul,Aubin.volume_eq hΩ hu hA he]

/-- Equality of the two scalar constants requires no connectedness of
the cscK locus. Nonemptiness rules out arbitrary constants on an empty fiber. -/
theorem same_scalar [Nonempty Y] {B : Forms n Y}
    (hΩ : Kahler Ω) (hA : Kahler A) (hB : Kahler B)
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (he' : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      B c z a b = Ω c z a b + ddc v c z a b)
    {k l : ℝ} (ha : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (A c) x = k)
    (hb : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (B c) x = l) :
    k = l := by
  let _ := Orbit.volume_finite hΩ
  have hp : 0 < (volumeOf Ω).real univ :=
    ENNReal.toReal_pos (Orbit.volume_positive hΩ isOpen_univ univ_nonempty).ne' (measure_ne_top _ _)
  exact mul_left_cancel₀ hp.ne' ((total_at_cscK hΩ hA hu he ha).symm.trans
    (total_at_cscK hΩ hB hv he' hb))

/-- For the scalar curvature average the K-energy is well defined
modulo constants, independently of the chosen normalization of potentials. -/
theorem energy_add_const (hΩ : Kahler Ω) (hA : Kahler A)
    (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    {k : ℝ} (hk : (∫ y, globalScalar Ω y ∂volumeOf Ω) = (volumeOf Ω).real univ * k)
    (r : ℝ) : energy Ω k (fun y => u y + r) = energy Ω k u := by
  let U := fun t y => u y + t
  have hU : SmoothAlong (n := n) univ U := fun c => ((along_const hu) c).add contDiffOn_fst
  have he' (t : ℝ) (c : Patch n Y) z (hz : z ∈ c.dom) (a b) :
      A c z a b = Ω c z a b + ddc (U t) c z a b := by
    unfold U
    rw [ddc_plus,he c z hz]
  have h₁ : Integrable (fun _ : Y => k) (volumeOf A) := integrable_volume hA continuous_const
  have h₂ := integrable_volume hA (globalScalar_continuous hA)
  have hd (t : ℝ) : HasDerivAt (fun s => energy Ω k (U s)) 0 t := by
    apply (energy_deriv hΩ hU (fun _ => hA) (regular_const hA) he' t k).congr_deriv
    have ht : timePotential U t = fun _ => 1 :=
      funext (fun y => ((hasDerivAt_id' t).const_add (u y)).deriv)
    simp only [ht,mul_one]
    rw [integral_sub h₁ h₂,integral_const,smul_eq_mul,total_eq hΩ hA hu he,
      Aubin.volume_eq hΩ hu hA he,hk,sub_self]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) r 0
  have hz : U 0 = u := by funext y; simp [U]
  rw [hz] at h
  exact h

end ComplexFiberBundle.Geometry.Mabuchi.KEnergy
end
