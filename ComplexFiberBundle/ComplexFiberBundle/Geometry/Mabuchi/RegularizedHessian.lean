import ComplexFiberBundle.Geometry.Mabuchi.RegularizedMax
import ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

private lemma real_deriv (F : ℝ → ℝ) (x s : ℝ) :
    fderiv ℝ F x s = deriv F x * s := by
  change fderiv ℝ F x s = fderiv ℝ F x 1 * s
  have h := map_smul (fderiv ℝ F x) s (1 : ℝ)
  simpa only [smul_eq_mul,mul_one,mul_comm] using h

private lemma real_hess {F : ℝ → ℝ} (h : ContDiff ℝ ∞ F) (x s : ℝ) :
    fderiv ℝ (fderiv ℝ F) x s s = deriv (deriv F) x * s^2 := by
  let B := ContinuousLinearMap.apply ℝ ℝ s
  have he : B ∘ (fderiv ℝ F) = fun y => deriv F y * s :=
    funext fun y => real_deriv F y s
  have h₁ := (B.hasFDerivAt.comp x
    (((h.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt))
  have hd : DifferentiableAt ℝ (deriv F) x :=
    (((contDiff_succ_iff_deriv (n := 1)).mp (h.of_le (by simp))).2.2.differentiable
      one_ne_zero) x
  have h₂ := hd.hasFDerivAt.mul_const s
  rw [he] at h₁
  have hh := DFunLike.congr_fun (h₁.unique h₂) s
  change fderiv ℝ (fderiv ℝ F) x s s = s * fderiv ℝ (deriv F) x s at hh
  rw [hh,real_deriv]
  ring

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E → ℝ} {z : E}

private lemma diff_near (hu : ContDiffAt ℝ ∞ u z) :
    ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ u x := by
  have h : ContDiffAt ℝ 1 u z := hu.of_le (by simp)
  exact (h.eventually (by simp)).mono fun _ hh => hh.differentiableAt_one

private lemma hess_add (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    fderiv ℝ (fderiv ℝ (fun x => u x + v x)) z =
    fderiv ℝ (fderiv ℝ u) z + fderiv ℝ (fderiv ℝ v) z := by
  have he : fderiv ℝ (fun x => u x + v x) =ᶠ[𝓝 z] fun x => fderiv ℝ u x + fderiv ℝ v x := by
    filter_upwards [diff_near hu,diff_near hv] with x h k
    exact (h.hasFDerivAt.add k.hasFDerivAt).fderiv
  rw [he.fderiv_eq]
  exact (((hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.add
    ((hv.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt).fderiv

private lemma hess_sub (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    fderiv ℝ (fderiv ℝ (fun x => u x - v x)) z =
    fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ v) z := by
  have he : fderiv ℝ (fun x => u x - v x) =ᶠ[𝓝 z] fun x => fderiv ℝ u x - fderiv ℝ v x := by
    filter_upwards [diff_near hu,diff_near hv] with x h k
    exact (h.hasFDerivAt.sub k.hasFDerivAt).fderiv
  rw [he.fderiv_eq]
  exact (((hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.sub
    ((hv.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt).fderiv

theorem smoothMax_contDiffAt (δ : ℝ) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun x => smoothMax δ (u x) (v x)) z :=
  hu.add ((chi_smooth δ).contDiffAt.comp z (hv.sub hu))

/-- The Hessian in one real direction is a convex combination plus
a nonnegative square, also at the endpoints of the smoothing interval. -/
theorem smoothMax_hessian (δ : ℝ) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z)
    (w : E) :
    fderiv ℝ (fderiv ℝ (fun x => smoothMax δ (u x) (v x))) z w w =
    (1 - deriv (chi δ) (v z - u z)) * fderiv ℝ (fderiv ℝ u) z w w +
      deriv (chi δ) (v z - u z) * fderiv ℝ (fderiv ℝ v) z w w +
      deriv (deriv (chi δ)) (v z - u z) * (fderiv ℝ (fun x => v x - u x) z w)^2 := by
  let d := fun x => v x - u x
  have hd : ContDiffAt ℝ ∞ d z := hv.sub hu
  have hg : ContDiffAt ℝ ∞ (chi δ) (d z) := (chi_smooth δ).contDiffAt
  change fderiv ℝ (fderiv ℝ (fun x => u x + (chi δ ∘ d) x)) z w w = _
  rw [hess_add hu (hg.comp z hd),add_apply,add_apply, secondChain (chi δ) d z hg hd,
    real_hess (chi_smooth δ),real_deriv (chi δ)]
  unfold d
  rw [hess_sub hv hu, sub_apply, sub_apply]
  ring

theorem smoothMax_strict {δ : ℝ} (hδ : 0 < δ)
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) (w w' : E) (b : ℝ)
    (hp : 0 < b + fderiv ℝ (fderiv ℝ u) z w w + fderiv ℝ (fderiv ℝ u) z w' w')
    (hq : 0 < b + fderiv ℝ (fderiv ℝ v) z w w + fderiv ℝ (fderiv ℝ v) z w' w') :
    0 < b + fderiv ℝ (fderiv ℝ (fun x => smoothMax δ (u x) (v x))) z w w +
      fderiv ℝ (fderiv ℝ (fun x => smoothMax δ (u x) (v x))) z w' w' := by
  have hs := chi_deriv_mem δ (v z - u z)
  have hn (q : E) := mul_nonneg (chi_second_nonneg hδ (v z - u z))
    (sq_nonneg (fderiv ℝ (fun x => v x - u x) z q))
  rw [smoothMax_hessian δ hu hv w, smoothMax_hessian δ hu hv w']
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]
    linarith only [hp,hn w,hn w']
  · linarith only [mul_pos h hq,mul_nonneg (sub_nonneg.mpr hs.2) hp.le,hn w,hn w']

end Normed

theorem smoothMax_positive {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {δ : ℝ} (hδ : 0 < δ) {Ω : Forms n Y} {u v : Y → ℝ} (c : Patch n Y)
    (z w : Coord n) (hu : ContDiffAt ℝ ∞ (u ∘ c.param) z)
    (hv : ContDiffAt ℝ ∞ (v ∘ c.param) z)
    (hp : 0 < Ω c z w (Complex.I • w) + ddc u c z w (Complex.I • w))
    (hq : 0 < Ω c z w (Complex.I • w) + ddc v c z w (Complex.I • w)) :
    0 < Ω c z w (Complex.I • w) + ddc (fun x => smoothMax δ (u x) (v x)) c z w (Complex.I • w) := by
  have hi (f : Y → ℝ) : 0 < Ω c z w (Complex.I • w) + ddc f c z w (Complex.I • w) ↔
      0 < 2 * Ω c z w (Complex.I • w) +
        fderiv ℝ (fderiv ℝ (f ∘ c.param)) z w w +
        fderiv ℝ (fderiv ℝ (f ∘ c.param)) z (Complex.I • w) (Complex.I • w) := by
    unfold ddc
    dsimp only
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
    constructor <;> intro h <;> linarith only [h]
  exact (hi _).mpr (smoothMax_strict hδ hu hv w (Complex.I • w)
    (2 * Ω c z w (Complex.I • w)) ((hi u).mp hp) ((hi v).mp hq))
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
