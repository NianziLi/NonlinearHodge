import ComplexFiberBundle.Geometry.Mabuchi.PerturbVolumeEstimate
import ComplexFiberBundle.Geometry.Mabuchi.JointScalarCurvature

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open Asymptotics OrbitMinimum

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  (ho : Kahler om)

/-- The chart expression of the scalar error measured against the
initial volume. The factor two in the potential is built into perturbForm. -/
def chartScalarRemainder (ho : Kahler om) (r : ℝ) (a : Scalar n Y) (c : Patch n Y)
    (s : ℝ) (x : Coord n) : ℝ :=
  (r - scalar (perturbForm om a s c) x) * volumeRatio om (perturbForm om a s) (c.param x) -
    s * (RealGradient.lich ho a).val (c.param x)

theorem chartScalarRemainder_smooth (r : ℝ) (a : Scalar n Y) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => chartScalarRemainder ho r a c p.1 p.2) (0,x) := by
  have hk : LocalKahler c.dom (perturbForm om a 0 c) := by
    rw [perturbForm_zero ho a]
    exact ho.1 c
  have hs := scalar_joint (η := fun s => perturbForm om a s c) hk hx
    (perturbForm_smooth ho a c 0 x hx)
  have hl : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => (RealGradient.lich ho a).val
      (c.param p.2)) (0,x) :=
    by
      have h := ((RealGradient.lich ho a).property.2 c x hx).comp
        (f := Prod.snd) ((0:ℝ),x) contDiffAt_snd
      exact h
  exact ((contDiffAt_const.sub hs).mul (perturb_ratio_smooth ho a c hx)).sub
    (contDiffAt_fst.mul hl)

theorem chartScalarRemainder_deriv {r : ℝ}
    (hr : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (om c) x = r)
    (a : Scalar n Y) (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
    HasDerivAt (fun s => chartScalarRemainder ho r a c s x) 0 0 := by
  have hs := (scalar_on_perturbation ho ⟨r,hr⟩ a).2.2 c x hx
  have hv : DifferentiableAt ℝ (fun s => volumeRatio om (perturbForm om a s) (c.param x)) 0 :=
    by
      have h := ((perturb_ratio_smooth ho a c hx).differentiableAt (by simp)).comp
        (f := fun t : ℝ => (t,x)) 0 (differentiableAt_id.prodMk (differentiableAt_const x))
      exact h
  apply (((hs.const_sub r).mul hv.hasDerivAt).sub
    ((hasDerivAt_id' (0:ℝ)).mul_const ((RealGradient.lich ho a).val (c.param x)))).congr_deriv
  rw [perturbForm_zero ho a,hr c x hx,volumeRatio_self ho]
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
