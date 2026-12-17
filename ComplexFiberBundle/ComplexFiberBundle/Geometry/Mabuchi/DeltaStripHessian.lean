import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope
import ComplexFiberBundle.Geometry.Mabuchi.OrbitVolumeRatio
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiStripComparison
import Batteries.Tactic.OpenPrivate
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialConnection WeakGeodesic OrbitMinimum
namespace ComplexFiberBundle.Geometry.Mabuchi.Aubin

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

open private directionRegular timeDirection spaceDirection evaluateSecond from
  ComplexFiberBundle.Geometry.Mabuchi.PotentialTimeCalculus
open private space_hess from ComplexFiberBundle.Geometry.Mabuchi.MabuchiStripHessian

/-- Hessian in a joint real space-time direction. -/
theorem stripDirection (hU : SmoothAlong (n := n) univ U)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) (t r : ℝ) (w : Coord n) :
    fderiv ℝ (fderiv ℝ (localPath c U)) (t,z) (r,w) (r,w) =
      r^2 * timePotential (timePotential U) t (c.param z) +
      2*r * fderiv ℝ (timePotential U t ∘ c.param) z w +
      fderiv ℝ (fderiv ℝ (U t ∘ c.param)) z w w := by
  let F := localPath c U
  let e : ℝ × Coord n := (1,0)
  let d : ℝ × Coord n := (0,w)
  let H := fderiv ℝ (fderiv ℝ F) (t,z)
  have hs (s : ℝ) (x : Coord n) (hx : x ∈ c.dom) : ContDiffAt ℝ ∞ F (s,x) :=
    (hU c).contDiffAt (prod_mem_nhds univ_mem (c.openDom.mem_nhds hx))
  have h := hs t z hz
  have et (s : ℝ) (x : Coord n) (hx : x ∈ c.dom) :
      timePotential U s (c.param x) = fderiv ℝ F (s,x) e :=
    (timeDirection (hs s x hx)).deriv
  have ht : timePotential (timePotential U) t (c.param z) = H e e := by
    change deriv (fun s => timePotential U s (c.param z)) t = _
    rw [funext (fun s => et s z hz)]
    exact (timeDirection (directionRegular h e)).deriv.trans (evaluateSecond h e e)
  have hm : fderiv ℝ (timePotential U t ∘ c.param) z w = H d e := by
    have he : timePotential U t ∘ c.param =ᶠ[𝓝 z] fun x => fderiv ℝ F (t,x) e :=
      (c.openDom.eventually_mem hz).mono (et t)
    rw [he.fderiv_eq]
    exact (spaceDirection (directionRegular h e) w).trans (evaluateSecond h e d)
  have hsym : H e d = H d e := h.isSymmSndFDerivAt (by simp) e d
  have hspace : H d d = fderiv ℝ (fderiv ℝ (U t ∘ c.param)) z w w := space_hess h w
  have heq : (r,w) = r • e + d := by simp [e,d]
  change H (r,w) (r,w) = _
  rw [heq,ht,hm,← hspace]
  simp only [map_add,map_smul,smul_apply,add_apply,smul_eq_mul,hsym]
  ring

/-- The mixed directions used by the weak envelope give the time
acceleration, two cross terms, and the new spatial metric. -/
theorem stripPair (hU : SmoothAlong (n := n) univ U)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) (t r s : ℝ) (w : Coord n) :
    2 * Ω c z w (Complex.I • w) +
      fderiv ℝ (fderiv ℝ (localPath c U)) (t,z) (r,w) (r,w) +
      fderiv ℝ (fderiv ℝ (localPath c U)) (t,z) (s,Complex.I • w) (s,Complex.I • w) =
      (r^2 + s^2) * timePotential (timePotential U) t (c.param z) +
      2*r * fderiv ℝ (timePotential U t ∘ c.param) z w +
      2*s * fderiv ℝ (timePotential U t ∘ c.param) z (Complex.I • w) +
      2 * ρ t c z w (Complex.I • w) := by
  rw [stripDirection hU c hz,stripDirection hU c hz,he t c z hz]
  simp only [ddc,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.Aubin
end
