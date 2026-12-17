import ComplexFiberBundle.Geometry.Mabuchi.GeneralScalarVariation
import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi.PotentialConnection
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private gradPair iotaGrad from
  ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeLieDerivative

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

/-- Smoothness of the metric gradient in the volume-transport convention. -/
theorem scalar_field_smooth (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (c : Patch n Y) : ContDiffOn ℝ ∞ (field Ω u c) c.dom := by
  intro z hz
  have ha := (hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
  have hf := (hu.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have hp : ContDiffAt ℝ ∞ (dcOne (u ∘ c.param)) z :=
    ((clmAt (rotateCovector n) _).comp z (dSmooth hf)).neg
  apply ContDiffAt.contDiffWithinAt
  refine smoothSolution ha hp ?_ ?_
  · filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact (good_in_chart hΩ c hw).2
  · filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact iotaGrad (Ω c) (u ∘ c.param) ((hΩ.1 c).2.2 w hw).2.2.1

theorem scalar_field_gradient (hΩ : Kahler Ω) (u : Y → ℝ) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) (a : Coord n) :
    Ω c z (field Ω u c z) (Complex.I • a) = fderiv ℝ (u ∘ c.param) z a :=
  DFunLike.congr_fun (gradPair (Ω c) (u ∘ c.param) ((hΩ.1 c).2.2 z hz).2.2.1) a

/-- Half the real gradient contracts into dᶜu, with dᶜu = −du ∘ J / 2. -/
theorem half_gradient_contraction (hΩ : Kahler Ω) (u : Y → ℝ) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) :
    Ω c z (((1/2 : ℝ) • field Ω u c) z) = dc (u ∘ c.param) z := by
  rw [Pi.smul_apply,map_smul]
  change (1/2 : ℝ) • Ω c z (localGrad (Ω c) (u ∘ c.param) z) = _
  rw [iotaGrad (Ω c) (u ∘ c.param) ((hΩ.1 c).2.2 z hz).2.2.1]
  ext a
  rw [smul_apply,smul_eq_mul,dcOne_apply,dc_apply]
  ring

theorem half_gradient_exterior (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    exteriorOne (fun y => Ω c y (((1/2 : ℝ) • field Ω u c) y)) z a b =
      ddc u c z a b := by
  have he : (fun y => Ω c y (((1/2 : ℝ) • field Ω u c) y)) =ᶠ[𝓝 z] dc (u ∘ c.param) :=
    (c.openDom.eventually_mem hz).mono fun y hy => half_gradient_contraction hΩ u c y hy
  have hd := dc_exterior ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz))
  have hm := congrArg (fun B : Bilinear n => B a b) hd
  change localExterior (dc (u ∘ c.param)) z a b = curv (u ∘ c.param) z a b at hm
  rw [localExterior,altJet_apply,curv_apply] at hm
  rw [exteriorOne,he.fderiv_eq,hm]
  rfl

variable [T2Space Y] [CompactSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

/-- For a smooth path Ω + ddᶜU(t), the scalar curvature derivative is
its spatial derivative along half the gradient of the speed, minus the
trace of the exterior derivative of the curvature variation covector. -/
theorem scalar_variation_potential (_hΩ : Kahler Ω)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    HasDerivAt (fun s => scalar (ρ s c) z)
      (fderiv ℝ (scalar (ρ t c)) z (((1/2 : ℝ) • field (ρ t) (timePotential U t) c) z) -
       traceA (ρ t c z) (localExterior
         (variationCovector (ρ t c) ((1/2 : ℝ) • field (ρ t) (timePotential U t) c)) z)) t := by
  have hu := smoothTime hU (t := t) univ_mem
  have hw : ContDiffOn ℝ ∞ ((1/2 : ℝ) • field (ρ t) (timePotential U t) c) c.dom :=
    (contDiffOn_const (c := (1/2 : ℝ))).smul (scalar_field_smooth (hρ t) hu c)
  refine scalar_variation_general (η := fun s => ρ s c) (t := t)
    c.openDom ((hρ t).1 c) hw ?_ hz ?_
  · intro x hx a b
    rw [half_gradient_exterior (hρ t) hu c x hx]
    have h := ((hasDerivAt_realDDC hU (t := t) univ_mem c x hx a b).div_const 2).const_add
      (Ω c x a b)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    apply h.congr_of_eventuallyEq
    filter_upwards with r
    rw [he r c x hx]
    ring
  · exact (hr c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds
      (show (t,z) ∈ univ ×ˢ c.dom from ⟨mem_univ _,hz⟩))

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
