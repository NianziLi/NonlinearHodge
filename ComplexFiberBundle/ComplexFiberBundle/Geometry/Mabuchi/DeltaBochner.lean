import ComplexFiberBundle.Geometry.Mabuchi.DeltaLocalCalculus
import ComplexFiberBundle.Geometry.Mabuchi.FlatDivergence

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {x : Coord n} {t : ℝ}

open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

variable {W Z : ℝ → Coord n → Coord n} {l : ℝ → Coord n → ℝ}

/-- The transport equations for a logarithmic density convert its
second derivatives into the weighted divergence of the acceleration
and the traces of the two squared Jacobians. -/
theorem local_bochner
    (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hZ : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => Z p.1 p.2) (t,x))
    (hd : ∀ᶠ p in 𝓝 (t,x), locD W l p.1 p.2 = rTrace (fderiv ℝ (W p.1) p.2))
    (hz : ∀ᶠ p in 𝓝 (t,x), locZ Z l p.1 p.2 = -rTrace (fderiv ℝ (Z p.1) p.2)) :
    let C := fun y => deriv (fun s => W s y) t -
      fderiv ℝ (W t) y (W t y) - fderiv ℝ (Z t) y (Z t y)
    locD W (locD W l) t x + locZ Z (locZ Z l) t x + fderiv ℝ (l t) x (C x) =
      rTrace (fderiv ℝ C x) + fderiv ℝ (l t) x (C x) +
      rTrace ((fderiv ℝ (W t) x).comp (fderiv ℝ (W t) x)) +
      rTrace ((fderiv ℝ (Z t) x).comp (fderiv ℝ (Z t) x)) := by
  have hZ' : ContDiffAt ℝ ∞ (Z t) x :=
    hZ.comp x (f := fun y => (t,y)) (contDiffAt_const.prodMk contDiffAt_id)
  have h₁ := locD_congr (l := locD W l) (f := fun s y => rTrace (fderiv ℝ (W s) y)) W hd
  have h₂ := locZ_congr (l := locZ Z l) (f := fun s y => -rTrace (fderiv ℝ (Z s) y)) Z hz
  have ha := FlatDivergence.acceleration (W := W) hW hZ'
  dsimp only
  rw [h₁,h₂,locD,locZ,fderiv_fun_neg,neg_apply]
  linear_combination ha

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
