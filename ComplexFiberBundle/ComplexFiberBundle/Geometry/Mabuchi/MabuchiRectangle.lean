import ComplexFiberBundle.Geometry.Mabuchi.MabuchiFirstVariation
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiSecondVariation
import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczKernel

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

variable {V : ℝ → ℝ → Y → ℝ} {B : ℝ → ℝ → Forms n Y}

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma rectangle_velocity
    (hV : SmoothFamily n (fun p : ℝ × ℝ => V p.1 p.2)) (s : ℝ) :
    SmoothAlong (n := n) univ (fun t => timePotential (V t) s) := by
  intro c
  let F := fun q : (ℝ × ℝ) × Coord n => V q.1.1 q.1.2 (c.param q.2)
  let l := fun p : ℝ × Coord n => ((p.1,s),p.2)
  let w : (ℝ × ℝ) × Coord n := ((0,1),0)
  have hl : ContDiff ℝ ∞ l :=
    (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have hd (p : ℝ × Coord n) (hp : p ∈ univ ×ˢ c.dom) :
      ContDiffAt ℝ ∞ F (l p) :=
    (hV c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds ⟨mem_univ _,hp.2⟩)
  apply ContDiffOn.congr (f := fun p => fderiv ℝ F (l p) w)
  · intro p hp
    exact ((((hd p hp).fderiv_right (by simp)).comp p hl.contDiffAt).clm_apply
      contDiffAt_const).contDiffWithinAt
  · intro p hp
    have h : HasDerivAt (fun a : ℝ => ((p.1,a),p.2)) w s :=
      ((hasDerivAt_const s p.1).prodMk (hasDerivAt_id s)).prodMk (hasDerivAt_const s p.2)
    exact (((hd p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h).deriv

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma rectangle_slice (hb : SmoothForms (fun p : ℝ × ℝ => B p.1 p.2))
    {l : ℝ → ℝ × ℝ} (hl : ContDiff ℝ ∞ l) :
    Regular (fun r => B (l r).1 (l r).2) := by
  intro c
  exact (hb c).comp (((hl.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
    (fun _ h => ⟨mem_univ _,h.2⟩)

/-- On a smooth two-parameter family the ordinary mixed derivative of
the energy is the Lichnerowicz pairing plus the first variation applied
to the covariant derivative of the second velocity. -/
theorem rectangle_deriv (hΩ : Kahler Ω)
    (hV : SmoothFamily n (fun p : ℝ × ℝ => V p.1 p.2))
    (hB : ∀ t s, Kahler (B t s))
    (hb : SmoothForms (fun p : ℝ × ℝ => B p.1 p.2))
    (he : ∀ t s (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      B t s c z a b = Ω c z a b + ddc (V t s) c z a b)
    (t s k : ℝ)
    (G : RealGradient (B t s) (timePotential (fun r => V r s) t))
    (H : RealGradient (B t s) (timePotential (V t) s)) :
    HasDerivAt (fun r => deriv (fun q => energy Ω k (V r q)) s)
      ((∫ y, (k - globalScalar (B t s) y) *
          Delta.D (fun r => B r s) (fun r => V r s) (fun r => timePotential (V r) s) t y
            ∂volumeOf (B t s)) + (1/2:ℝ) * ∫ y, G.pairing H y ∂volumeOf (B t s)) t := by
  have ht : ContDiff ℝ ∞ (fun r : ℝ => (r,s)) := contDiff_id.prodMk contDiff_const
  have h₁ : SmoothAlong (n := n) univ (fun r => V r s) := smooth_line hV ht
  have h₂ : Regular (fun r => B r s) := rectangle_slice hb ht
  apply (second_deriv hΩ h₁ (fun r => hB r s) h₂ (fun r => he r s)
    (rectangle_velocity hV s) t k G H).congr_of_eventuallyEq
  filter_upwards with r
  have hs : ContDiff ℝ ∞ (fun a : ℝ => (r,a)) := contDiff_const.prodMk contDiff_id
  exact (energy_deriv hΩ (U := V r) (smooth_line hV hs) (hB r)
    (rectangle_slice hb hs) (he r) s k).deriv

theorem diagonal_deriv (hΩ : Kahler Ω)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t k : ℝ) (G : RealGradient (ρ t) (timePotential U t)) :
    HasDerivAt (deriv (fun r => energy Ω k (U r)))
      ((∫ y, (k - globalScalar (ρ t) y) * Delta.D ρ U (timePotential U) t y
          ∂volumeOf (ρ t)) + (1/2:ℝ) * ∫ y, G.pairing G y ∂volumeOf (ρ t)) t := by
  apply (second_deriv hΩ hU hρ hr he (Delta.smooth_time hU) t k G G).congr_of_eventuallyEq
  exact Eventually.of_forall fun r => (energy_deriv hΩ hU hρ hr he r k).deriv

/-- Positivity of the covariant Hessian, including the equality case.
The criterion is pointwise in time and requires no geodesic existence. -/
theorem hessian_nonneg (hΩ : Kahler Ω)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t k : ℝ) (G : RealGradient (ρ t) (timePotential U t)) :
    let q := deriv (deriv (fun r => energy Ω k (U r))) t -
      ∫ y, (k - globalScalar (ρ t) y) * Delta.D ρ U (timePotential U) t y ∂volumeOf (ρ t)
    0 ≤ q ∧ (q = 0 ↔ ∀ c, ContDiffOn ℂ ∞ (G.W c) c.dom) := by
  dsimp only
  rw [(diagonal_deriv hΩ hU hρ hr he t k G).deriv,add_sub_cancel_left]
  constructor
  · exact mul_nonneg (by norm_num) (integral_nonneg (G.pairing_nonnegative (hρ t)))
  · rw [mul_eq_zero,or_iff_right (by norm_num : (1:ℝ)/2 ≠ 0),
      volumeOf_eq_dV (hρ t),dV_eq_kahlerVolume (hρ t),← G.pairing_integral (hρ t) G,
      G.energy_zero_iff (hρ t),G.kernel (hρ t)]

end ComplexFiberBundle.Geometry.Mabuchi.KEnergy
end
