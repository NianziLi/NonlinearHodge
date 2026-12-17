import ComplexFiberBundle.Geometry.Mabuchi.StripStrict
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → ℝ} {p : E}

def d2 (f : E → ℝ) (p v : E) : ℝ := fderiv ℝ (fderiv ℝ f) p v v

theorem d2_axpy (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (b : ℝ) (v : E) :
    d2 (fun x => f x + b * g x) p v = d2 f p v + b * d2 g p v := by
  have he : fderiv ℝ (fun x => f x + b * g x) =ᶠ[𝓝 p]
      fun x => fderiv ℝ f x + b • fderiv ℝ g x := by
    filter_upwards [(hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with q hq hq'
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.add
      ((hq'.differentiableAt (by simp)).hasFDerivAt.const_smul b)).fderiv
  have df := ((hf.fderiv_right (show (1:ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have dg := ((hg.fderiv_right (show (1:ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt
    (by simp)).hasFDerivAt
  unfold d2
  rw [he.fderiv_eq]
  have e : fderiv ℝ (fun x => fderiv ℝ f x + b • fderiv ℝ g x) p =
      fderiv ℝ (fderiv ℝ f) p + b • fderiv ℝ (fderiv ℝ g) p :=
    (df.add (dg.const_smul b)).fderiv
  rw [e]
  rfl

theorem d2_sub (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (v : E) :
    d2 (fun x => f x - g x) p v = d2 f p v - d2 g p v := by
  simpa only [neg_one_mul, sub_eq_add_neg] using d2_axpy hf hg (-1) v

theorem d2_affine {G : F → ℝ} (T : E →L[ℝ] F) (b : F)
    (hf : ContDiffAt ℝ ∞ G (T p + b)) (v : E) :
    d2 (fun x => G (T x + b)) p v = d2 G (T p + b) (T v) := by
  let R := fun x => T x + b
  have hd : fderiv ℝ R = fun _ => T := funext fun _ => (T.hasFDerivAt.add_const b).fderiv
  change fderiv ℝ (fderiv ℝ (G ∘ R)) p v v = _
  rw [secondChain G R p hf (T.contDiff.contDiffAt.add contDiffAt_const),hd,fderiv_fun_const]
  change fderiv ℝ G (T p + b) 0 + d2 G (T p + b) (T v) = _
  rw [map_zero,zero_add]

theorem d2_proj {G : F → ℝ} (T : E →L[ℝ] F)
    (hf : ContDiffAt ℝ ∞ G (T p)) (v : E) :
    d2 (fun x => G (T x)) p v = d2 G (T p) (T v) := by
  simpa only [add_zero] using d2_affine (G := G) (p := p) T 0 (by simpa using hf) v

theorem d2_time (T : E →L[ℝ] ℝ) (L : ℝ) (p v : E) :
    d2 (fun x => T x * T x - L * T x) p v = 2 * (T v)^2 := by
  let D := T.smulRight T
  have h : fderiv ℝ (fun x => T x * T x - L * T x) =
      fun x => T x • T + T x • T - L • T := by
    funext x
    exact ((T.hasFDerivAt.mul T.hasFDerivAt).sub (T.hasFDerivAt.const_smul L)).fderiv
  have h' : fderiv ℝ (fun x => T x • T + T x • T - L • T) p = D + D :=
    ((D.hasFDerivAt.add D.hasFDerivAt).sub_const (L • T)).fderiv
  rw [d2,h,h']
  change T v * T v + T v * T v = _
  ring

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift
end
